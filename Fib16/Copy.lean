import Fib16.Scans

/-!
# Shared copy operation of 227683

Use the working names, with qA = 2. Lists run from high to low.
The same scan covers ordinary pairs and the intermediate Fibonacci
configuration with an additional atom and pending 0011 packets.
-/
set_option autoImplicit false
namespace Fib16
open Rad
open Hist (word bars atoms front count)
open Tape (U V T std temp Tile Code copies)
open Tape.Code (left_app right_app left_bars right_bars)

theorem wordLength {n : Nat} {xs : List Nat} (lo : 2 ≤ n) (h : Hist.Valid n xs) :
    (word n xs).length = n - 2 + xs.length := by
  induction xs generalizing n with
  | nil => simp [word, bars]
  | cons x xs ih =>
    obtain ⟨a,b,c⟩ := h
    simp only [word, List.length_append, List.length_cons, bars, List.length_replicate, ih a c]
    omega

private theorem joinRun {i j : Nat} {a b c : Cfg 16}
    (x : run machine i a = b) (y : run machine j b = c) :
    run machine (i+j) a = c := by
  rw [run_add,x,y]

private theorem rightAtoms (i : Nat) (r : Side) :
    std.right (atoms i) r = copies V.R i r := by
  induction i generalizing r with
  | zero => rfl
  | succ i ih =>
    unfold atoms at *
    rw [List.replicate_succ, Code.right, ih]
    exact Tape.lastCopy _ _ _

/-- A0 selects the second X, leaving a block of i+1 Xs to its right.
The two scans use i = 0 for a pair and i = 1 for a Fibonacci pass. -/
private theorem selectX (d k i r : Nat) (p : List Bool) :
    run machine (2*d+3)
      (atR qA (std.left (bars d ++ true::p) (U.L blank))
        (V.R (copies V.R i (std.rs k (packets r))))) =
      atL qE (std.left p (U.L blank))
        (std.right (front k i (bars (d+1))) (packets r)) := by
  let l := std.left p (U.L blank)
  let t := V.R (copies V.R i (std.rs k (packets r)))
  have pre (s t : Side) : run machine 1 (atR qA s (V.R t)) =
      atL qK s (V.R t) := rfl
  have post (s t : Side) : run machine 2 (atL qK (V.L s) t) =
      atL qE s (U.R t) := rfl
  have act := scanKY d (V.L l) t
  unfold front
  rw [show 2*d+3=1+2*d+2 by omega, left_app, left_bars,
      right_app, right_app, right_bars, right_bars, rightAtoms]
  exact joinRun (joinRun (pre _ _) act) (post _ _)

/-- Cross the suffix in C. Turn on the blank pair or the next
packet, then restore the suffix in K up to the temporary cursor. -/
private theorem push (k r : Nat) (u : List Bool) (l : Side) :
    run machine (4*(u.length+k)+11)
      (atR qC (V.L l) (std.right u (V.R (std.rs k (packets r))))) =
      atL qE l (U.R (std.right u
        (V.R (V.R (std.rs (k + min 1 r) (packets (r-1))))))) := by
  let tail := std.rs (k + min 1 r) (packets (r-1))
  let m := temp.left u (V.L l)
  let out := std.right u (V.R (V.R tail))
  have go := scanC (true::u) (V.L l) (std.rs k (packets r))
  have turn := growCap k r (T.L m)
  have ins : run machine 4 (atL qM (T.L m) (U.R tail)) =
      atL qK m (V.R (V.R tail)) := rfl
  have ret := scanK u (V.L l) (V.R (V.R tail))
  have stop : run machine 2 (atL qK (V.L l) out) = atL qE l (U.R out) := rfl
  rw [show 4*(u.length+k)+11=2*(true::u).length+(4*k+3)+4+2*u.length+2 by
    rw [List.length_cons]; omega]
  exact joinRun (joinRun (joinRun (joinRun go turn) ins) ret) stop

private theorem emitOne (k i r : Nat) (u : List Bool) (l : Side) :
    run machine (4*(k+i+u.length)+14)
      (atL qE (U.L l) (std.right (front k i u) (packets r))) =
      atL qE l (std.right
        (front (k+min 1 r) (i+1) (u++[false])) (packets (r-1))) := by
  have p := push k r (atoms i ++ u) l
  have pre (s : Side) : run machine 3 (atL qE (U.L l) s) = atR qC (V.L l) s := rfl
  rw [show 4*(k+i+u.length)+14=3+(4*((atoms i ++ u).length+k)+11) by
    rw [List.length_append]; unfold atoms; rw [List.length_replicate]; omega,
    run_add, pre]
  unfold front atoms
  rw [List.replicate_succ (n:=i+1), List.replicate_succ (n:=i)]
  simp only [right_app, Code.right, right_bars] at p ⊢
  exact p

/-- Cost bound for selection, all copies and the F sweep. -/
def copyCost (d k i : Nat) (p : List Bool) :=
  2*d+3 +
  ((count p + 1) * (4 * (k+i+(d+1)+p.length+2*count p) + 14) + 2*p.length) +
  (3 + 2 * (k+i+(d+1)+p.length+2*count p+4))

theorem turnP (l : Side) : run machine 5 (atR qF l blank) = atL qP l blank := by
  change atL qP l (O (O (O blank))) = _
  simp only [blank_head]

/-- Bound the remaining donor scan by charging one copy per Y.
The extra 1 accounts for the mandatory low Y. -/
private def donorCost (k i : Nat) (u p : List Bool) :=
  (count p + 1) * (4*(k+i+u.length+p.length+2*count p)+14) + 2*p.length

private theorem payY (k i r : Nat) (u p : List Bool) :
    4*(k+i+u.length)+14 +
      donorCost (k+min 1 r) (i+1) (u++[false]) p ≤ donorCost k i u (false::p) := by
  have h := Nat.mul_le_mul_left (count p+1)
    (show 4*(k+min 1 r+(i+1)+(u.length+1)+p.length+2*count p)+14 ≤
        4*(k+i+u.length+(p.length+1)+2*(count p+1))+14 by omega)
  unfold donorCost
  simp only [count, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
  rw [Nat.succ_mul (count p+1)]
  omega

private theorem payX (k i : Nat) (u p : List Bool) :
    2 + donorCost k i (u++[true]) p ≤ donorCost k i u (true::p) := by
  unfold donorCost
  simp only [count, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
  rw [show k+i+(u.length+1)+p.length=k+i+u.length+(p.length+1) by omega]
  omega

private theorem cursor (k i r : Nat) (u p : List Bool) :
    BPath machine
      (atL qE (std.left p (U.L blank)) (std.right (front k i u) (packets r)))
      0 (donorCost k i u p)
      (atL qE blank (std.right
        (front (k+min (count p+1) r) (i+(count p+1)) (u++p) ++ [false])
        (packets (r-(count p+1))))) := by
  induction p generalizing k i r u with
  | nil =>
    have done := BPath.exact (emitOne k i r u blank)
    have eq : front (k+min 1 r) (i+1) (u++[false]) =
        front (k+min 1 r) (i+1) u ++ [false] :=
      (List.append_assoc _ _ _).symm
    rw [eq] at done
    rw [List.append_nil, count]
    exact done.weaken (Nat.zero_le _) (by simp [donorCost, count])
  | cons b p ih =>
    cases b
    · have more := ih (k+min 1 r) (i+1) (r-1) (u++[false])
      rw [List.append_assoc,
          show k+min 1 r + min (count p+1) (r-1)=k+min (count (false::p)+1) r by
            rw [count]; omega,
          show i+1+(count p+1)=i+(count (false::p)+1) by rw [count]; omega,
          show r-1-(count p+1)=r-(count (false::p)+1) by rw [count]; omega] at more
      have one := BPath.exact (emitOne k i r u (std.left p (U.L blank)))
      exact (one.trans more).weaken (Nat.zero_le _) (payY _ _ _ _ _)
    · have more := ih k i r (u++[true])
      have eq : front k i (u++[true]) = front k i u ++ [true] :=
        (List.append_assoc _ _ _).symm
      rw [eq, right_app, List.append_assoc] at more
      have skip (l r : Side) :
          run machine 2 (atL qE (V.L l) r) = atL qE l (V.R r) := rfl
      exact ((BPath.exact (skip _ _)).trans more).weaken (Nat.zero_le _) (payX _ _ _ _)

private theorem sweep (v : List Bool) (r : Nat) :
    run machine (3 + 2*(v.length+1))
      (atL qE blank (std.right (v++[false]) (packets r))) =
      atR qF (std.left v (U.L blank)) (packets r) := by
  have enter (s : Side) :
      run machine 3 (atL qE blank (U.R s)) = atR qF blank (U.R s) := by
    change atR qF (O blank) (U.R s) = _
    rw [blank_head]
  have e : run machine 3 (atL qE blank (std.right (v++[false]) (packets r))) =
      atR qF blank (std.right (v++[false]) (packets r)) := by
    rw [right_app]
    exact enter _
  have f := scanF (v++[false]) blank (packets r)
  rw [left_app,List.length_append] at f
  exact joinRun e f

/-- The shared sweep. Ordinary reduction takes i=r=0, whereas a
Fibonacci pass takes i=1, k=0 and r packets at the right edge. -/
theorem copySweep (d k i r : Nat) (p : List Bool) :
    BPath machine
      (atR qA (std.left (bars d ++ true::p) (U.L blank))
        (V.R (copies V.R i (std.rs k (packets r)))))
      1 (copyCost d k i p)
      (atR qF
        (std.left
          (front (k + min (count p + 1) r) (i + (count p + 1)) (bars (d+1) ++ p))
          (U.L blank))
        (packets (r - (count p + 1)))) := by
  let v := front (k + min (count p + 1) r) (i + (count p + 1)) (bars (d+1) ++ p)
  have first := BPath.exact (selectX d k i r p)
  have mid := cursor k i r (bars (d+1)) p
  have last := BPath.exact (sweep v (r - (count p+1)))
  refine ((first.trans mid).trans last).weaken (by omega) ?_
  have h : v.length+1 ≤ k+i+(d+1)+p.length+2*count p+4 := by
    simp only [v, front, bars, atoms, List.length_append, List.length_replicate]
    omega
  unfold copyCost donorCost
  rw [show (bars (d+1)).length=d+1 from List.length_replicate]
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _) _

end Fib16
