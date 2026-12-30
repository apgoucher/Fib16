import Fib16.Tables.Basic
import Fib16.Machine

/-! At arbitrary positive width the row recurrence agrees with the pair
reduction and projects to every dyadic divisor. A decreasing sum of
weights bounds the total number of steps on a short input stack. -/

set_option autoImplicit false
namespace Fib16
open Hist Laver

variable {W k x y : Nat} {xs : List Nat}

/-- Evaluate the stack in top-first order, at its actual width. -/
def mixFold (W : Nat) (xs : List Nat) : Nat := xs.foldl (op W) 0

theorem projectFoldFrom (hW : 0 < W) (hd : 2^k ∣ W) (xs : List Nat) (hx : x < W) :
    xs.foldl (op W) x % 2^k = xs.foldl (table k) (x % 2^k) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y xs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih (op_lt hW x y),
        projection (Nat.two_pow_pos k) hW hd (regular k) x hx y]
    simp only [table, Nat.mod_mod]

theorem projectFold (hW : 0 < W) (hd : 2^k ∣ W) (xs : List Nat) :
    mixFold W xs % 2^k = xs.foldl (table k) 0 := by
  rw [mixFold, projectFoldFrom hW hd xs hW, Nat.zero_mod]

private theorem foldRangeFrom (hW : 3 ≤ W) (ok : Valid (W-1) xs) (hx : x < W)
    (lo : x = 0 ∨ 2 ≤ x) :
    xs.foldl (op W) x = 0 ∨ 2 ≤ xs.foldl (op W) x ∧ xs.foldl (op W) x < W := by
  induction xs generalizing x with
  | nil => exact lo.imp_right fun h => ⟨h,hx⟩
  | cons y xs ih =>
    obtain ⟨hy,hy',tail⟩ := ok
    apply ih (tail.raise hy') (op_lt (by omega) x y)
    rcases lo with rfl | h
    · rw [op_zero, Nat.mod_eq_of_lt (show y < W by omega)]
      exact Or.inr hy
    · exact (op_rise hx y).imp_right fun h' => by omega

theorem foldRange (hW : 3 ≤ W) (ok : Valid (W-1) xs) :
    mixFold W xs = 0 ∨ 2 ≤ mixFold W xs ∧ mixFold W xs < W :=
  foldRangeFrom hW ok (show 0 < W by omega) (Or.inl rfl)

theorem mixFold_replicate (hx : x < W) (y : Nat) :
    mixFold W (List.replicate y (x+1)) = op W x y := by
  unfold mixFold
  induction y with
  | zero => rw [op_col_zero]; rfl
  | succ y ih =>
    rw [List.replicate_succ', List.foldl_append, ih, op_step hx]
    rfl

/-- A maximal pair disappears, including all copies of the temporary label W. -/
def reduced (W x y : Nat) (xs : List Nat) :=
  if x+1 = W then xs else List.replicate y (x+1) ++ xs

theorem mixFold_pair (hx : x < W) (y : Nat) (xs : List Nat) :
    mixFold W (x::y::xs) = mixFold W (reduced W x y xs) := by
  rw [mixFold, List.foldl_cons, List.foldl_cons, op_zero, Nat.mod_eq_of_lt hx, reduced]
  split
  · have hr := op_rise hx y
    have ht := op_lt (show 0 < W by omega) x y
    rw [show op W x y = 0 by omega]
    rfl
  · rw [mixFold, List.foldl_append, ← mixFold_replicate hx y]
    rfl

private theorem reduced_valid (hi : x < W) (le : y ≤ x) (lo : 2 ≤ y)
    (ok : Valid y xs) : Valid (W-1) (reduced W x y xs) := by
  unfold reduced
  split
  · exact ok.raise (by omega)
  · exact repeatValid (by omega) (by omega) (ok.raise (by omega)) y

/-- A copy of a label x pays for fewer than W copies of its successor. -/
def potential (W : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => W^(W-1-x) + potential W xs

private theorem length_le_potential (hW : 0 < W) (xs : List Nat) :
    xs.length ≤ potential W xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.length_cons, potential]
    have := Nat.pow_pos (n := W-1-x) hW
    omega

private theorem potential_le (hW : 3 ≤ W) (ok : Valid (W-1) xs) :
    potential W xs ≤ xs.length * W^(W-3) := by
  induction xs with
  | nil => simp [potential]
  | cons x xs ih =>
    obtain ⟨lo,hi,tail⟩ := ok
    rw [List.length_cons, Nat.succ_mul, potential, Nat.add_comm]
    exact Nat.add_le_add (ih (tail.raise hi)) (Nat.pow_le_pow_right (by omega) (by omega))

theorem initialPotential (hW : 3 ≤ W) (ok : Valid (W-1) xs) (short : xs.length ≤ 2*W) :
    potential W xs ≤ W^W := by
  calc
    _ ≤ xs.length * W^(W-3) := potential_le hW ok
    _ ≤ W^2 * W^(W-3) := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul_right _ (Nat.le_trans short (Nat.mul_le_mul_right _ (by omega)))
    _ ≤ W^W := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)

private theorem potential_replicate (W x y : Nat) (xs : List Nat) :
    potential W (List.replicate y x ++ xs) = y * W^(W-1-x) + potential W xs := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [List.replicate_succ, List.cons_append, potential, ih, Nat.succ_mul]
    omega

theorem potential_drop (hi : x < W) (le : y ≤ x) (xs : List Nat) :
    potential W (reduced W x y xs) < potential W (x::y::xs) := by
  rw [potential, potential, reduced]
  have pos : 0 < W := by omega
  split
  · have := Nat.pow_pos (n := W-1-x) pos
    omega
  · rw [potential_replicate]
    have lt : y * W^(W-1-(x+1)) < W^(W-1-x) := by
      calc
        _ < W * W^(W-1-(x+1)) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos pos)
        _ = W^(W-1-x) := by
          rw [Nat.mul_comm, ← Nat.pow_succ, show (W-1-(x+1)).succ = W-1-x by omega]
    omega

private def cost (W : Nat) := 50*W*(W+W^W)

private theorem cost_le (hW : 3 ≤ W) : cost W * W^W ≤ W^(5*W) := by
  have pos : 0 < W := by omega
  have c : 50 ≤ W^4 := Nat.le_trans (by decide : 50 ≤ 3^4) (Nat.pow_le_pow_left hW 4)
  have lt : W ≤ W^W := by
    simpa only [Nat.pow_one] using (Nat.pow_le_pow_right pos (show 1 ≤ W by omega))
  have a : W+W^W ≤ W^W * W := by
    calc
      _ ≤ W^W * 2 := by rw [Nat.mul_two]; omega
      _ ≤ W^W * W := Nat.mul_le_mul_left _ (by omega)
  calc
    _ ≤ W^4 * W * (W^W * W) * W^W :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ c) a)
    _ ≤ W^(5*W) := by
      rw [← Nat.pow_succ, ← Nat.pow_succ, ← Nat.pow_add, ← Nat.pow_add]
      exact Nat.pow_le_pow_right pos (by omega)

/-- The physical interface used by the evaluator. -/
def PairSpec : Prop :=
  ∀ {W x y : Nat} {xs : List Nat}, x < W → y ≤ x → 2 ≤ y → Valid y xs →
    BPath machine (stage W (x::y::xs)) 1 (50*W*(W+xs.length))
      (stage W (if x+1=W then xs else List.replicate y (x+1) ++ xs))

private theorem evalPotential (pair : PairSpec) (hW : 3 ≤ W) (n : Nat) (cap : n ≤ W^W)
    (ok : Valid (W-1) xs) (budget : potential W xs ≤ n) :
    BPath machine (stage W xs) 0 (cost W * n) (stage W (result (mixFold W xs) [])) := by
  induction n generalizing xs with
  | zero =>
    have := length_le_potential (show 0 < W by omega) xs
    have h : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs
    exact (BPath.refl _ _).weaken (Nat.le_refl _) (Nat.zero_le _)
  | succ n ih =>
    match xs with
    | [] => exact (BPath.refl _ _).weaken (Nat.le_refl _) (Nat.zero_le _)
    | [x] =>
      obtain ⟨lo,hi,_⟩ := ok
      rw [mixFold, List.foldl_cons, List.foldl_nil, op_zero,
          Nat.mod_eq_of_lt (show x < W by omega), result, ite_eq_right (by omega : x ≠ 0)]
      exact (BPath.refl _ _).weaken (Nat.le_refl _) (Nat.zero_le _)
    | x::y::xs =>
      obtain ⟨_,hx,lo,le,v⟩ := ok
      have hi : x < W := by omega
      have len := length_le_potential (show 0 < W by omega) (x::y::xs)
      rw [List.length_cons, List.length_cons] at len
      have price : 50*W*(W+xs.length) ≤ cost W :=
        Nat.mul_le_mul_left _ (by omega)
      have drop := potential_drop hi le xs
      have rest := ih (by omega) (reduced_valid hi le lo v) (by omega)
      rw [mixFold_pair hi y xs, Nat.mul_succ]
      exact ((pair hi le lo v).trans rest).weaken (Nat.zero_le _) (by omega)

/-- The input length bound is needed only on entry. The decreasing
potential controls every intermediate stack and its evaluation time. -/
theorem evalBound (pair : PairSpec) (hW : 3 ≤ W) (ok : Valid (W-1) xs)
    (short : xs.length ≤ 2 * W) :
    BPath machine (stage W xs) 0 (W^(5*W)) (stage W (result (mixFold W xs) [])) :=
  (evalPotential pair hW (W^W) (Nat.le_refl _) ok (initialPotential hW ok short)).weaken
    (Nat.le_refl _) (cost_le hW)

end Fib16
