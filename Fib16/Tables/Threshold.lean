import Fib16.Tables.Congruence

/-!
First-row period thresholds. We use the positive-order and exponent
conventions of Beren's Rush16 and the AstraMath audit. An arbitrary
witness of reachability supplies a finite table. At positive input,
the valuation in this one table computes the threshold directly.
-/

set_option autoImplicit false
namespace Astra
open Laver

def Hit (k s : Nat) : Prop := 1 ≤ s ∧ 2^k ≤ period s

def Reaches (k : Nat) : Prop := ∃ s, Hit k s

def FirstHit (k s : Nat) : Prop := Hit k s ∧ ∀ t, Hit k t → s ≤ t

variable {k s : Nat}

/-- In every projection of a single table, a hit is decided by comparing
the projection order with the valuation in the original table. -/
private theorem hitIn {r : Nat} (le : r ≤ s) (k : Nat) :
    Hit (k+1) r ↔ act s 1 k < r := by
  obtain ⟨i, _, size⟩ := rowPeriod_power r 1
  have zero : r ≤ act s 1 k ↔ i ≤ k := by
    rw [act, v_table le, size, Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)]
  rw [Hit, period, size, Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
  omega

theorem hit_succ_iff (k s : Nat) : Hit (k+1) s ↔ act s 1 k < s :=
  hitIn (Nat.le_refl s) k

/-- The witness is only used to choose an ambient order. -/
noncomputable def q : (k : Nat) → Reaches k → Nat
  | 0, _ => 1
  | k+1, p => act p.choose 1 k + 1

private theorem firstAt (h : Hit (k+1) s) : FirstHit (k+1) (act s 1 k + 1) := by
  have room : act s 1 k + 1 ≤ s := (hit_succ_iff k s).mp h
  refine ⟨(hitIn room k).mpr (Nat.lt_succ_self _), ?_⟩
  intro t ht
  rcases Nat.le_total t s with ts | st
  · exact (hitIn ts k).mp ht
  · exact Nat.le_trans room st

theorem q_spec (p : Reaches k) : FirstHit k (q k p) := by
  cases k with
  | zero => exact ⟨⟨Nat.le_refl 1, (period_spec 1 1).pos⟩, fun _ hit => hit.1⟩
  | succ i => exact firstAt p.choose_spec

theorem q_visible (p : Hit (k+1) s) (h : Reaches (k+1)) :
    q (k+1) h = act s 1 k + 1 := by
  obtain ⟨h₁, lo⟩ := firstAt p
  obtain ⟨h₂, hi⟩ := q_spec h
  exact Nat.le_antisymm (hi _ h₁) (lo _ h₂)

end Astra
