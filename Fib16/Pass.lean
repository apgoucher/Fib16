import Fib16.Copy

/-! One Fibonacci pass. The integer W is the target width.
    See Appendix B of Paper/Fib16.tex for tape pictures and the three cases. -/
set_option autoImplicit false
namespace Fib16
open Rad
open Tape (U V std)
open Hist (word bars atoms front count Valid)

variable {W a b : Nat} {xs : List Nat}

/-- F has crossed the active word. The next cell is either the start of
a packet or the first exterior blank. -/
private def passEdge (a b : Nat) (xs : List Nat) (k r : Nat) : Cfg 16 :=
  atR qF (std.left (front k a (bars (b-a) ++ word a xs)) (U.L blank)) (packets r)

private theorem turnNext (l : Side) (r : Nat) :
    run machine 4 (atR qF l (packets (r+1))) = atR qA l (V.R (V.R (packets r))) := by
  rfl

private theorem edgeNext (lo : 2 ≤ a) (lt : a < b) (ok : Valid a xs) (more : a+b ≤ W) :
    run machine 4 (passEdge a b xs (a-1) (W-b-(a-1))) =
      passCfg W b (a+b) (List.replicate a b ++ xs) := by
  unfold passEdge passCfg front
  rw [show W-b-(a-1) = W-(a+b)+1 by omega, turnNext,
    Hist.repeatWord (n:=b) (by omega) (Nat.le_refl b) (ok.raise (Nat.le_of_lt lt)) a,
    Hist.stretch lo (Nat.le_of_lt lt) ok, show a+b-b-1=a-1 by omega,
    show bars (b-b)=[] by rw [Nat.sub_self]; rfl, List.nil_append]
  simp only [atoms, List.replicate_succ, List.cons_append, List.append_assoc]

private theorem edgeLast (lo : 2 ≤ a) (lt : a < b) (hi : b ≤ W) (ok : Valid a xs) :
    run machine 5 (passEdge a b xs (W-b) 0) =
      stage W (List.replicate (a+1) b ++ xs) := by
  unfold passEdge stage cfgW front
  rw [packets, turnP, Hist.repeatWord (n:=b) (by omega) hi (ok.raise (Nat.le_of_lt lt)) (a+1),
    Hist.stretch lo (Nat.le_of_lt lt) ok]

private theorem passSweep (W : Nat) (lo : 2 ≤ a) (lt : a < b) (ok : Valid a xs) :
    BPath machine (passCfg W a b xs) 1 (copyCost (b-a-1) 0 1 (word a xs))
      (passEdge a b xs (min (a-1) (W-b)) (W-b-(a-1))) := by
  have h := copySweep (b-a-1) 0 1 (W-b) (word a xs)
  rw [Hist.wordBars lo ok, show a-2+1=a-1 by omega, Nat.zero_add,
    show 1+(a-1)=a by omega, show b-a-1+1=b-a by omega] at h
  exact h

private theorem passCost (lo : 2 ≤ a) (lt : a < b) (hi : b ≤ W)
    (ok : Valid a xs) (len : xs.length + 4 = b) :
    copyCost (b-a-1) 0 1 (word a xs) + 5 + 2*(a+1) ≤ 100*W^2 := by
  unfold copyCost
  rw [wordLength lo ok, Hist.wordBars lo ok]
  have h := Nat.mul_le_mul (show a-2+1 ≤ W by omega)
    (show 4*(0+1+(b-a-1+1)+(a-2+xs.length)+2*(a-2))+14 ≤ 16*W+14 by omega)
  rw [Nat.mul_add W, Nat.mul_left_comm W 16 W, Nat.mul_comm W 14] at h
  have hW : W ≤ W*W := Nat.le_mul_of_pos_right W (by omega)
  rw [Nat.pow_two]
  omega

/-- There is at least one packet left after the donors have been copied. -/
theorem passNext (lo : 2 ≤ a) (lt : a < b) (ok : Valid a xs)
    (len : xs.length + 4 = b) (more : a+b ≤ W) :
    BPath machine (passCfg W a b xs) 1 (100*W^2)
      (passCfg W b (a+b) (List.replicate a b ++ xs)) := by
  have h := passSweep W lo lt ok
  rw [Nat.min_eq_left (show a-1 ≤ W-b by omega)] at h
  have t := passCost lo lt (show b ≤ W by omega) ok len
  exact (h.trans (BPath.exact (edgeNext lo lt ok more))).weaken (by omega) (by omega)

/-- On the final pass retain time for deleting all pending copies of W
if b = W. When b < W these copies have label b and they all survive. -/
theorem passLast (lo : 2 ≤ a) (lt : a < b) (hi : b ≤ W) (ok : Valid a xs)
    (len : xs.length + 4 = b) (stop : W < a+b) :
    BPath machine (passCfg W a b xs) 1 (100*W^2 - 2*(a+1))
      (stage W (List.replicate (a+1) b ++ xs)) := by
  have h := passSweep W lo lt ok
  rw [Nat.min_eq_right (show W-b ≤ a-1 by omega), show W-b-(a-1)=0 by omega] at h
  have t := passCost lo lt hi ok len
  exact (h.trans (BPath.exact (edgeLast lo lt hi ok))).weaken (by omega) (by omega)

end Fib16
