import Fib16.Seed
import Fib16.Fold
import Fib16.Pair
import Fib16.Refill

/-!
# The first halt across successive trials

Use one budget per refill and one per stack evaluation. At trial k the
budget at its width bounds every earlier budget as well. The singleton
detector fits one further budget.
-/

set_option autoImplicit false
namespace Fib16
open Rad
open Hist (result)

private abbrev trialWidth (k : Nat) := 5 * 2^k
private abbrev budget (W : Nat) := W^(5*W)

private theorem width_ge {k : Nat} (h : 1 ≤ k) : 10 ≤ trialWidth k := by
  have p : 2^1 ≤ 2^k := Nat.pow_le_pow_right (by decide) h
  unfold trialWidth
  omega

private theorem width_step (k : Nat) : trialWidth (k+1) = 2 * trialWidth k := by
  unfold trialWidth
  rw [Nat.pow_succ]
  omega

private theorem budget_mono {V W : Nat} (h : V ≤ W) (pos : 0 < W) :
    budget V ≤ budget W :=
  Nat.le_trans (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_right pos (by omega))

private theorem refill_budget {W : Nat} (h : 10 ≤ W) : 1000 * W^3 ≤ budget W := by
  have c : 1000 ≤ W^3 := Nat.pow_le_pow_left h 3
  calc
    1000 * W^3 ≤ W^3 * W^3 := Nat.mul_le_mul_right _ c
    _ = W^(3+3) := (Nat.pow_add _ _ _).symm
    _ ≤ budget W := Nat.pow_le_pow_right (by omega) (by omega)

private theorem detector_budget {W : Nat} (h : 10 ≤ W) : 2*W+6 ≤ budget W := by
  have p : W ≤ W^3 := Nat.le_self_pow (by decide) W
  exact Nat.le_trans (by omega) (refill_budget h)

private theorem total_budget {k : Nat} (h : 1 ≤ k) :
    2*k * budget (trialWidth k) + (2*trialWidth k+6) ≤
      (5*trialWidth k)^(5*trialWidth k) := by
  have bound : 2*k+1 ≤ 5^(5*trialWidth k) := by
    have p : k < 2^k := Nat.lt_two_pow_self
    have q : 5*trialWidth k < 5^(5*trialWidth k) := Nat.lt_pow_self (by decide)
    unfold trialWidth at *
    omega
  rw [Nat.mul_pow]
  apply Nat.le_trans _ (Nat.mul_le_mul_right (budget (trialWidth k)) bound)
  rw [Nat.succ_mul (2*k)]
  exact Nat.add_le_add_left (detector_budget (width_ge h)) _

private theorem first_after {c d : Cfg 16} {t s : Nat}
    (p : run machine t c = d) (live : d.state ≠ none) (stop : First machine d s) :
    First machine c (t+s) := by
  refine ⟨by rw [run_add, p]; exact stop.1, ?_⟩
  intro i hi
  by_cases h : i ≤ t
  · exact before_live (by rw [p]; exact live) h
  · rw [show i = t + (i-t) by omega, run_add, p]
    exact stop.2 (i-t) (by omega)

/-- At the end of a trial the result is still at the P checkpoint.
    The retry or detector has not yet run. -/
private theorem through_trial {k : Nat} (hk : 1 ≤ k)
    (before : ∀ i, 1 ≤ i → i < k → mixFold (trialWidth i) (seed (trialWidth i)) = 0) :
    BPath machine (Rad.start (by decide)) k (2*k * budget (trialWidth k))
      (stage (trialWidth k) (result (mixFold (trialWidth k) (seed (trialWidth k))) [])) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hw := width_ge hk
    have enter : BPath machine (Rad.start (by decide)) (k+1)
        ((2*k+1) * budget (trialWidth (k+1)))
        (stage (trialWidth (k+1)) (seed (trialWidth (k+1)))) := by
      by_cases h : k = 0
      · subst k
        rw [show 2*0+1 = 1 by decide, Nat.one_mul]
        exact blankBound.weaken (Nat.le_refl _) (refill_budget hw)
      · have hk' : 1 ≤ k := by omega
        have hv := width_ge hk'
        have prev := ih hk' (fun i hi lt => before i hi (by omega))
        rw [result, ite_eq_left (before k hk' (Nat.lt_succ_self k))] at prev
        have next := refillBound (trialWidth k) (by omega)
        rw [← width_step k] at next
        have le : trialWidth k ≤ trialWidth (k+1) := by rw [width_step]; omega
        rw [Nat.succ_mul (2*k)]
        exact (prev.trans next).weaken (Nat.le_refl _) (Nat.add_le_add
          (Nat.mul_le_mul_left _ (budget_mono le (by omega))) (refill_budget hw))
    have hseed : 6 ≤ trialWidth (k+1) := by omega
    have done := evalBound @pairBound (by omega) (seedValid hseed) (seedLength hseed)
    rw [show 2*(k+1) = 2*k+1+1 by omega, Nat.succ_mul (2*k+1)]
    exact enter.trans done

/-- The first nonzero mixed fold gives the first physical halt on blank. -/
theorem runBound {k : Nat} (hk : 1 ≤ k)
    (ok : mixFold (5*2^k) (seed (5*2^k)) ≠ 0)
    (before : ∀ i, 1 ≤ i → i < k → mixFold (5*2^i) (seed (5*2^i)) = 0) :
    ∃ t, First machine (Rad.start (by decide)) t ∧ k ≤ t ∧
      t ≤ (5*(5*2^k))^(5*(5*2^k)) := by
  have hw := width_ge hk
  have trials := through_trial hk before
  rw [result, ite_eq_right ok] at trials
  obtain ⟨t,lo,hi,path⟩ := trials
  have hseed : 6 ≤ trialWidth k := by omega
  obtain ⟨left,right⟩ := (foldRange (by omega) (seedValid hseed)).resolve_left ok
  have final := first_after path (by simp [stage,cfgW,atL]) (detectorFirst left right)
  exact ⟨_,final,Nat.le_trans lo (Nat.le_add_right _ _),
    Nat.le_trans (Nat.add_le_add_right hi _) (total_budget hk)⟩

end Fib16
