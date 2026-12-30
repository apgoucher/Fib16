import Fib16.Copy

/-!
# Pair reduction and the exact singleton halt

We cut a trial at P on the last bit, before erasing the high gap.
See Appendix A of `Paper/Fib16.tex`. Tiles and labels are stored rightmost first.
-/
set_option autoImplicit false
namespace Fib16

open Rad Tape Hist
open Tape.Code (left_app left_bars)

/-- A high atom labelled by the width itself is erased in two steps. -/
theorem dropTop (W : Nat) (xs : List Nat) :
    run machine 2 (stage W (W :: xs)) = stage W xs := by
  unfold stage cfgW
  rw [word, Nat.sub_self]
  change atL qP (std.left (word W xs) (U.L blank)) (O (O blank)) = _
  simp only [blank_head]

theorem dropTopMany (W i : Nat) (xs : List Nat) :
    run machine (2*i) (stage W (List.replicate i W ++ xs)) = stage W xs := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ, List.cons_append, show 2*(i+1)=2+2*i by omega,
      run_add, dropTop, ih]

private theorem trimOne (l : Side) :
    run machine 2 (atL qP (U.L l) blank) = atL qA l blank := by
  change atL qA l (O (O blank)) = _
  simp only [blank_head]

private theorem trimRun (k : Nat) (l : Side) :
    run machine (2+2*k) (atL qP (U.L (std.ls k l)) blank) =
      atL qA l (std.rs k blank) := by
  rw [run_add, trimOne, scanAY]

/-- Trim the last gap and stop at A reading the zero of the high X. -/
theorem trimAtom (k : Nat) (u : List Bool) :
    run machine (2*k+3) (cfgW (bars (k+1) ++ true :: u)) =
      atR qA (std.left u (U.L blank)) (V.R (std.rs k blank)) := by
  unfold cfgW
  rw [left_app, left_bars, show 2*k+3=2+2*k+1 by omega, run_add]
  change run machine 1 (run machine (2+2*k)
    (atL qP (U.L (std.ls k (V.L (std.left u (U.L blank))))) blank)) = _
  rw [trimRun]
  rfl

/-- The empty stage reaches the blank immediately to the left of all marks. -/
theorem emptyTrim {W : Nat} (h : 3 ≤ W) :
    run machine (2*(W-1)) (stage W []) =
      atR qA blank (O (ones (2*(W-2)) blank)) := by
  unfold stage cfgW
  rw [word, left_bars, show 2*(W-1)=2+2*(W-2) by omega]
  have e : std.ls (W-2) (U.L blank) = U.L (std.ls (W-2) blank) :=
    lastCopy U.L (W-2) blank
  rw [e, trimRun, rs_ones]
  rfl

private def singletonTail (W x : Nat) :=
  std.rs (x-2) (V.R (std.rs (W-(x+1)) blank))

private def pending (W x : Nat) : Cfg 16 :=
  atR qO blank (I (I (U.R (singletonTail W x))))

def stopped (W x : Nat) : Cfg 16 :=
  ⟨none, blank, I (U.R (singletonTail W x))⟩

theorem stopped_state (W x : Nat) : (stopped W x).state = none := rfl

private theorem toDetector (k d : Nat) :
    run machine (2*d+8)
      (atR qA (std.ls d (U.L blank)) (V.R (std.rs k blank))) =
      atR qO blank (I (I (U.R (std.rs d (V.R (std.rs k blank)))))) := by
  rw [show 2*d+8=1+2*d+7 by omega, run_add, run_add]
  change run machine 7 (run machine (2*d)
    (atL qK (std.ls d (U.L blank)) (V.R (std.rs k blank)))) = _
  rw [scanKY]
  rfl

private theorem penultimate {W x : Nat} (lo : 2 ≤ x) (hi : x < W) :
    run machine (2*W+5) (stage W [x]) = pending W x := by
  unfold stage
  rw [word, word, show W-x=W-(x+1)+1 by omega,
      show 2*W+5 = 2*(W-(x+1))+3+(2*(x-2)+8) by omega,
      run_add, trimAtom, left_bars]
  exact toDetector _ _

theorem detectorRun {W x : Nat} (lo : 2 ≤ x) (hi : x < W) :
    run machine (2*W+6) (stage W [x]) = stopped W x := by
  rw [show 2*W+6=2*W+5+1 by omega, run_add, penultimate lo hi]
  change (⟨none, O blank, I (U.R (singletonTail W x))⟩ : Cfg 16) = _
  rw [blank_head]
  rfl

theorem detectorFirst {W x : Nat} (lo : 2 ≤ x) (hi : x < W) :
    First machine (stage W [x]) (2*W+6) :=
  first_of_last (penultimate lo hi) (by simp [pending, atR]) rfl

theorem detectorBound {W x : Nat} (lo : 2 ≤ x) (hi : x < W) :
    BPath machine (stage W [x]) 1 (2*W+6) (stopped W x) :=
  ⟨2*W+6, by omega, Nat.le_refl _, detectorRun lo hi⟩

private theorem pairCost {W x y : Nat} {xs : List Nat}
    (hi : x < W) (le : y ≤ x) (lo : 2 ≤ y) (ok : Hist.Valid y xs) :
    2*(W-(x+1))+3 + copyCost (x-y) (W-(x+1)) 0 (word y xs) + 5 + 2*y ≤
      50*W*(W+xs.length) := by
  unfold copyCost
  rw [wordLength lo ok, Hist.wordBars lo ok]
  have h := Nat.mul_le_mul (show y-2+1 ≤ W by omega)
    (show 4*(W-(x+1)+0+(x-y+1)+(y-2+xs.length)+2*(y-2))+14 ≤
      17*(W+xs.length) by omega)
  rw [Nat.mul_left_comm W 17] at h
  have hS : W+xs.length ≤ W*(W+xs.length) :=
    Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.mul_assoc 50]
  omega

/-- One untrimmed reduction. The new labels are allowed to equal W. -/
private theorem pairRaw {W x y : Nat} {xs : List Nat}
    (hi : x < W) (le : y ≤ x) (lo : 2 ≤ y) (ok : Hist.Valid y xs) :
    BPath machine (stage W (x :: y :: xs)) 1
      (2*(W-(x+1))+3 + copyCost (x-y) (W-(x+1)) 0 (word y xs) + 5)
      (stage W (List.replicate y (x+1) ++ xs)) := by
  have sweep := copySweep (x-y) (W-(x+1)) 0 0 (word y xs)
  simp only [Nat.min_zero, Nat.zero_sub, Nat.add_zero, Nat.zero_add,
    packets, copies] at sweep
  have pre := BPath.exact (trimAtom (W-(x+1)) (bars (x-y) ++ true :: word y xs))
  have path := (pre.trans sweep).trans (BPath.exact (turnP _))
  unfold front at path
  rw [Hist.wordBars lo ok, show y-2+1+1=y by omega, show x-y+1=x+1-y by omega] at path
  unfold stage
  rw [word, word, show W-x=W-(x+1)+1 by omega,
    Hist.repeatWord (n:=x+1) (by omega) hi (ok.raise (by omega)) y,
    Hist.stretch lo (show y ≤ x+1 by omega) ok]
  exact path.weaken (by omega) (Nat.le_refl _)

/-- Reduce the top pair. A maximal head entails erasing every emitted X. -/
theorem pairBound {W x y : Nat} {xs : List Nat}
    (hi : x < W) (le : y ≤ x) (lo : 2 ≤ y) (ok : Hist.Valid y xs) :
    BPath machine (stage W (x :: y :: xs)) 1 (50*W*(W+xs.length))
      (stage W (if x+1=W then xs else List.replicate y (x+1) ++ xs)) := by
  have raw := pairRaw hi le lo ok
  have cost := pairCost hi le lo ok
  split
  · rename_i h
    rw [h] at raw cost
    exact (raw.trans (BPath.exact (dropTopMany W y xs))).weaken (by omega) cost
  · exact raw.weaken (Nat.le_refl _) (by omega)

end Fib16
