import Fib16.Projection
import Fib16.Adjacent
import Fib16.Short

/-! The upper comparison implies an actual success, even though
projection need not detect every mixed-width success. -/
set_option autoImplicit false
namespace Fib16
open Laver Astra Astra.Table

def trial (k : Nat) := mixFold (5*2^k) (seed (5*2^k))

variable {s : Nat}

theorem theta_large (hs : 17 ≤ s) (live : act s 1 (act s 1 (act s 1 16)) < s) :
    act s 14 (act s 1 4) < theta s := by
  have u := upper live
  have h := Nat.lt_of_le_of_lt u.r14r15 (Nat.lt_trans u.r15lt live)
  have p : act s 1 16 < s := Nat.lt_of_le_of_lt
    (Nat.le_trans (act_ge (act_le ..) 1) (act_ge (act_le ..) 1)) live
  have d := descent p
  have five : 5 ≤ act s 5 2 :=
    Nat.le_trans (by decide : 5 ≤ 17)
      (Nat.le_trans d.mu17 (Nat.le_of_lt (Nat.lt_trans d.muTau d.tauSigma)))
  exact Nat.lt_of_lt_of_le (Grid.g5 hs h) (act_mono five)

theorem success (hs : 17 ≤ s) (live : act s 1 (act s 1 (act s 1 16)) < s) :
    trial (theta s + 1) ≠ 0 := by
  have u := upper live
  have cap := Nat.lt_trans u.r15lt live
  have less : theta s + 1 ≤ act s 15 (act s 1 4) := Nat.lt_of_le_of_lt u.thetaLe u.rLt
  have ks : theta s + 1 ≤ s := Nat.le_trans less (Nat.le_of_lt cap)
  have hk : 7 ≤ theta s + 1 := by
    have m := act_ge (show 15 ≤ s by omega) 1
    have l := act_ge (act_le s 1 15) 1
    have j := act_ge (act_le s 1 (act s 1 15)) 1
    have lo := Fib16.adjacent live
    have r := u.r8r14
    have t := theta_large hs live
    omega
  have hw := wide hk
  obtain ⟨x,hx⟩ := seed_suffix hw
  intro zero
  have z := congrArg (· % 2^(theta s + 1)) zero
  rw [trial, hx, projectFold (by omega) (Nat.dvd_mul_left _ _), seedTail_project
    (by omega) less x,Nat.zero_mod] at z
  rw [← Nat.dvd_iff_mod_eq_zero, ← le_v ks, folded u] at z
  omega

/-- A zero after projection alone would be insufficient here. -/
theorem retry (hs : 17 ≤ s) (live : act s 1 (act s 1 (act s 1 16)) < s)
    {k : Nat} (hk : 1 ≤ k) (hi : k ≤ act s 14 (act s 1 4)) : trial k = 0 := by
  by_cases low : k ≤ 6
  · exact smallRetry hk low
  have u := upper live
  have h := Nat.lt_of_le_of_lt u.r14r15 (Nat.lt_trans u.r15lt live)
  obtain ⟨a,fit,rem,e⟩ := intermediate hs (by omega) hi h (Nat.le_trans hi u.r14r15)
  exact e.trans (Short.vanish rfl (by omega) fit rem)

/-- Descend from a successful trial to the first one. -/
private theorem leastTrial (n : Nat) (hn : 1 ≤ n) (ok : trial n ≠ 0) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ trial k ≠ 0 ∧ ∀ i, 1 ≤ i → i < k → trial i = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ i, 1 ≤ i ∧ i < n ∧ trial i ≠ 0
    · obtain ⟨i,hi,lt,p⟩ := e
      obtain ⟨k,hk,le,q,f⟩ := ih i lt hi p
      exact ⟨k,hk,Nat.le_trans le (Nat.le_of_lt lt),q,f⟩
    · refine ⟨n,hn,Nat.le_refl _,ok,?_⟩
      intro i hi lt
      exact Classical.byContradiction fun h => e ⟨i,hi,lt,h⟩

theorem firstTrial (hs : 17 ≤ s) (live : act s 1 (act s 1 (act s 1 16)) < s) :
    ∃ k, 1 ≤ k ∧ act s 14 (act s 1 4) < k ∧ k ≤ theta s + 1 ∧
      trial k ≠ 0 ∧ ∀ i, 1 ≤ i → i < k → trial i = 0 := by
  obtain ⟨k,hk,le,q,f⟩ := leastTrial _ (Nat.succ_pos _) (success hs live)
  exact ⟨k,hk,Nat.lt_of_not_ge fun bad => q (retry hs live hk bad),le,q,f⟩

end Fib16
