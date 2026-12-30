import Fib16.Semantics

/-!
# From labels to a tape

The stack representation and two-bit stream conventions are adapted from
Beren's Rush16 audit. Lists of labels and lists of tiles run from the
physical right end of the tape to the left. In these lists false denotes
a gap and true an atom. The mandatory low-end gap is supplied by the
caller, outside `word`.
-/
set_option autoImplicit false

namespace Hist

/-- A nonincreasing stack with all labels between 2 and the given bound. -/
def Valid : Nat → List Nat → Prop
  | _, [] => True
  | n, x :: xs => 2 ≤ x ∧ x ≤ n ∧ Valid x xs

theorem Valid.raise {n m : Nat} {xs : List Nat} (h : Valid n xs) (le : n ≤ m) :
    Valid m xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨lo, hi, tail⟩ := h
    exact ⟨lo, Nat.le_trans hi le, tail⟩

theorem repeatValid {i m : Nat} {xs : List Nat} (lo : 2 ≤ i) (hi : i ≤ m)
    (v : Valid i xs) (k : Nat) : Valid m (List.replicate k i ++ xs) := by
  apply Valid.raise _ hi
  induction k with
  | zero => exact v
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    exact ⟨lo, Nat.le_refl i, ih⟩

def result (z : Nat) (xs : List Nat) := if z = 0 then xs else z :: xs

abbrev bars (i : Nat) := List.replicate i false
abbrev atoms (i : Nat) := List.replicate i true

def count : List Bool → Nat
  | [] => 0
  | true :: u => count u
  | false :: u => count u + 1

def word : Nat → List Nat → List Bool
  | n, [] => bars (n-2)
  | n, x :: xs => bars (n-x) ++ true :: word x xs

/-- A block of atoms followed physically by k gaps, on top of u. -/
def front (k i : Nat) (u : List Bool) := bars k ++ atoms (i+1) ++ u

private theorem countBars (k : Nat) (u : List Bool) :
    count (bars k ++ u) = count u + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show bars (k+1) = false :: bars k from List.replicate_succ,
        List.cons_append, count, ih, Nat.add_assoc]

theorem wordBars {n : Nat} {xs : List Nat} (lo : 2 ≤ n) (h : Valid n xs) :
    count (word n xs) = n-2 := by
  induction xs generalizing n with
  | nil => simpa [count, word] using countBars (n-2) []
  | cons x xs ih =>
    obtain ⟨hx, hi, tail⟩ := h
    rw [word, countBars, count, ih hx tail]
    omega

theorem stretch {n m : Nat} {xs : List Nat} (lo : 2 ≤ n) (le : n ≤ m)
    (h : Valid n xs) : word m xs = bars (m-n) ++ word n xs := by
  cases xs with
  | nil =>
    simp only [word, bars, List.replicate_append_replicate,
      show m-n+(n-2) = m-2 by omega]
  | cons x xs =>
    have hx := h.2.1
    simp only [word, bars, ← List.append_assoc, List.replicate_append_replicate,
      show m-n+(n-x) = m-x by omega]

theorem repeatWord {n m : Nat} {xs : List Nat} (lo : 2 ≤ n) (le : n ≤ m)
    (h : Valid n xs) (i : Nat) :
    word m (List.replicate i n ++ xs) = bars (m-n) ++ atoms i ++ word n xs := by
  rw [stretch lo le (repeatValid lo (Nat.le_refl n) h i), List.append_assoc]
  apply congrArg (bars (m-n) ++ ·)
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ, List.cons_append, word, ih]
    simp [atoms, bars, List.replicate_succ]

end Hist

namespace Tape
open Rad
open Hist (bars)

/-- Bits in physical left-to-right order. Both streams are nearest bit first. -/
structure Tile where
  first : Bool
  second : Bool

abbrev Tile.L (t : Tile) (l : Side) := cons t.second (cons t.first l)
abbrev Tile.R (t : Tile) (r : Side) := cons t.first (cons t.second r)

def copies (f : Side → Side) : Nat → Side → Side
  | 0, s => s
  | k+1, s => f (copies f k s)

theorem lastCopy (f : Side → Side) (k : Nat) (s : Side) :
    copies f k (f s) = copies f (k+1) s := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg f ih

structure Code where
  gap : Tile
  atom : Tile

abbrev U : Tile := ⟨true, true⟩
abbrev V : Tile := ⟨false, true⟩
abbrev T : Tile := ⟨true, false⟩
abbrev std : Code := ⟨U, V⟩
abbrev temp : Code := ⟨U, T⟩

namespace Code
variable (a : Code)

abbrev part (b : Bool) := if b then a.atom else a.gap

def left : List Bool → Side → Side
  | [], l => l
  | b :: u, l => (a.part b).L (left u l)

def right : List Bool → Side → Side
  | [], r => r
  | b :: u, r => right u ((a.part b).R r)

abbrev ls := copies a.gap.L
abbrev rs := copies a.gap.R

theorem left_app (u v : List Bool) (l : Side) :
    a.left (u ++ v) l = a.left u (a.left v l) := by
  induction u with
  | nil => rfl
  | cons b u ih => exact congrArg (a.part b).L ih

theorem right_app (u v : List Bool) (r : Side) :
    a.right (u ++ v) r = a.right v (a.right u r) := by
  induction u generalizing r with
  | nil => rfl
  | cons b u ih => exact ih ((a.part b).R r)

theorem left_bars (k : Nat) (l : Side) : a.left (bars k) l = a.ls k l := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show bars (k+1) = false :: bars k from List.replicate_succ]
    exact congrArg a.gap.L ih

theorem right_bars (k : Nat) (r : Side) : a.right (bars k) r = a.rs k r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show bars (k+1) = bars k ++ [false] from List.replicate_succ',
      right_app, ih]
    rfl

end Code
end Tape
