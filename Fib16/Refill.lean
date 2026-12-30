import Fib16.Pass
import Fib16.Seed
import Fib16.Pair
import Fib16.Packet

/-! Bounded refill at every doubled width and the initial trial from blank. -/
set_option autoImplicit false
namespace Fib16
open Rad Hist

/-- Continue while a packet remains. At the last step erase temporary
copies of the width itself, or keep the extra copy if b is smaller. -/
theorem passesBound {W a b : Nat} {xs : List Nat}
    (lo : 2 ≤ a) (lt : a < b) (hi : b ≤ W) (ok : Valid a xs)
    (len : xs.length + 4 = b) :
    BPath machine (passCfg W a b xs) 1 ((W-b+1)*(100*W^2)) (stage W (expand W a b xs)) := by
  rw [expand]
  split
  · split
    · have one := passNext lo lt ok len (show a+b ≤ W by omega)
      have rest := passesBound (a:=b) (b:=a+b) (xs:=List.replicate a b ++ xs)
        (by omega) (by omega) (show a+b ≤ W by omega)
        (repeatValid (by omega) (by omega) (ok.raise (by omega)) _)
        (by rw [List.length_append,List.length_replicate]; omega)
      refine (one.trans rest).weaken (by omega) ?_
      rw [Nat.add_comm, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    · have one := passLast lo lt hi ok len (by omega)
      refine one.weaken (Nat.le_refl _) ?_
      exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_mul_of_pos_left _ (by omega))
  · have eq : b = W := by omega
    subst eq
    have one := passLast lo lt hi ok len (by omega)
    obtain ⟨t,h1,h2,h3⟩ := one
    refine ⟨t+2*(a+1),by omega,?_,?_⟩
    · rw [Nat.sub_self, Nat.zero_add, Nat.one_mul]
      omega
    · rw [run_add,h3,dropTopMany]
termination_by W-b
decreasing_by omega

private theorem width_cube (W : Nat) (hw : 0 < W) : W ≤ W^2 ∧ W^2 ≤ W^3 := by
  constructor
  · rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ hw
  · rw [Nat.pow_succ W 2]
    exact Nat.le_mul_of_pos_right _ hw

/-- Once A reaches the unary input, build the packets and run the passes. -/
theorem setupBound (W : Nat) (h : 6 ≤ W) :
    BPath machine (setup (W-4) 0) 1 (900*W^3) (stage W (seed W)) := by
  have pass := passesBound (a:=3) (b:=6) (xs:=[3,2]) (by decide) (by decide) h
      (by simp [Valid]) rfl
  refine ((BPath.exact (packet_to_pass W h)).trans pass).weaken (by omega) ?_
  have sq : (W-4)^2 ≤ W^2 := by
    rw [Nat.pow_two,Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have costs := Nat.mul_le_mul_right (100*W^2) (show W-6+1 ≤ W by omega)
  rw [Nat.mul_left_comm W 100, Nat.mul_comm W (W^2), ← Nat.pow_succ, show Nat.succ 2=3 by rfl] at costs
  obtain ⟨_,_⟩ := width_cube W (by omega)
  omega

/-- Refill doubles the width after every vanishing trial. -/
theorem refillBound (w : Nat) (h : 3 ≤ w) :
    BPath machine (stage w []) 1 (1000*(2*w)^3) (stage (2*w) (seed (2*w))) := by
  have trim : run machine (2*(w-1)) (stage w []) = setup (2*w-4) 0 := by
    rw [emptyTrim h,setup_zero,show 2*(w-2)=2*w-4 by omega]
  refine ((BPath.exact trim).trans (setupBound (2*w) (by omega))).weaken (by omega) ?_
  obtain ⟨_,_⟩ := width_cube (2*w) (by omega)
  omega

/-- The blank run enters the same construction at target width ten. -/
theorem blankBound :
    BPath machine (start (n:=16) (by decide)) 1 (1000*10^3) (stage 10 (seed 10)) := by
  exact ((BPath.exact blank_to_setup).trans (setupBound 10 (by decide))).weaken
    (by decide) (by decide)

end Fib16
