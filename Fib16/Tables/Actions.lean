import Fib16.FiniteActions
import Fib16.Tables.Periods
import Fib16.Tables.Algebra

/-!
# The action of a row on capped 2-adic valuations

The valuation and its arithmetic come from `Fib16.FiniteTable`.
The interface below uses the concrete family `Fib16.tables` and connects
its action to the row periods and composition operations used by Fib16.
-/
set_option autoImplicit false

namespace Laver
open Fib16

abbrev v := FiniteTable.signature

theorem v_le (s x : Nat) : v s x ≤ s :=
  FiniteTable.signature_le s x

theorem le_v {r s : Nat} (h : r ≤ s) (x : Nat) : r ≤ v s x ↔ 2^r ∣ x :=
  (FiniteTable.le_signature s x r h).trans Nat.dvd_iff_mod_eq_zero.symm

theorem v_top (s x : Nat) : v s x = s ↔ x % 2^s = 0 := by
  have z := FiniteTable.le_signature s x s (Nat.le_refl s)
  exact ⟨fun h => z.mp (Nat.le_of_eq h.symm),
         fun h => Nat.le_antisymm (v_le s x) (z.mpr h)⟩

theorem v_ne {s x : Nat} (h : x < 2^s) : v s x < s ↔ x ≠ 0 := by
  have same := v_top s x
  rw [Nat.mod_eq_of_lt h] at same
  exact ⟨fun lt z => (Nat.ne_of_lt lt) (same.mpr z),
    fun nz => Nat.lt_of_le_of_ne (v_le s x) (fun eq => nz (same.mp eq))⟩

theorem v_pow {r s : Nat} (h : r ≤ s) : v s (2^r) = r := by
  have spec : ∀ i, i ≤ s → (i ≤ v s (2^r) ↔ i ≤ r) :=
    fun i hi => (FiniteTable.le_signature s _ i hi).trans (FiniteTable.pow_mod_zero_iff r i)
  exact Nat.le_antisymm ((spec _ (v_le _ _)).mp (Nat.le_refl _))
    ((spec r h).mpr (Nat.le_refl _))

theorem v_mod (s x : Nat) : v s (x % 2^s) = v s x := by
  apply FiniteTable.signature_ext
  intro r hr
  rw [Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 hr)]

def act (s a t : Nat) : Nat := v s (table s a (2^t))

def Fix (s a u : Nat) : Prop := ∀ i, i < u → act s a i = i

theorem act_eq_canonical (s a t : Nat) : act s a t = FiniteTable.act tables s a t :=
  congrArg (v s) (table_mul s a (2^t))

theorem v_table {r s : Nat} (h : r ≤ s) (a x : Nat) :
    r ≤ v s (table s a x) ↔ rowPeriod r a ∣ x := by
  rw [le_v h, Nat.dvd_iff_mod_eq_zero, project h, zero_iff]

theorem act_spec (s a x : Nat) : v s (table s a x) = act s a (v s x) := by
  rw [act_eq_canonical, table_mul]
  exact FiniteTable.signature_mul tables s a x

theorem act_le (s a t : Nat) : act s a t ≤ s :=
  FiniteTable.signature_le s _

theorem act_ge {s t : Nat} (h : t ≤ s) (a : Nat) : t ≤ act s a t := by
  rw [act_eq_canonical]
  exact FiniteTable.le_act tables s a t h

theorem act_top (s a : Nat) : act s a s = s :=
  Nat.le_antisymm (act_le ..) (act_ge (Nat.le_refl s) a)

theorem act_mono {s a u w : Nat} (h : u ≤ w) : act s a u ≤ act s a w := by
  rw [act_eq_canonical, act_eq_canonical]
  exact FiniteTable.act_mono tables s a h

theorem act_strict {s a u w : Nat} (hu : act s a u < s) (h : u < w) :
    act s a u < act s a w := by
  rw [act_eq_canonical] at hu
  rw [act_eq_canonical, act_eq_canonical]
  exact Nat.le_trans (FiniteTable.act_next tables s a u hu)
    (FiniteTable.act_mono tables s a h)

theorem act_fix_below (s a : Nat) : Fix s a (v s a) := by
  intro i hi
  rw [act_eq_canonical]
  exact FiniteTable.fixes_below_signature tables s a i hi

theorem act_moves {s a : Nat} (h : v s a < s) : v s a < act s a (v s a) := by
  rw [act_eq_canonical]
  exact FiniteTable.signature_lt_act tables s a h

theorem fix_iff {s u : Nat} (h : u ≤ s) (a : Nat) : Fix s a u ↔ u ≤ v s a := by
  constructor
  · intro f
    apply Nat.le_of_not_gt
    intro bad
    exact (Nat.ne_of_gt (act_moves (Nat.lt_of_lt_of_le bad h))) (f _ bad)
  · exact fun le i hi => act_fix_below s a i (Nat.lt_of_lt_of_le hi le)

theorem act_zero {s t : Nat} (h : t ≤ s) : act s 0 t = t := by
  rcases Nat.eq_or_lt_of_le h with rfl | lt
  · exact act_top _ 0
  · exact act_fix_below s 0 t (by rw [v, FiniteTable.signature_zero]; exact lt)

theorem act_comp (s a b t : Nat) :
    act s (comp s a b) t = act s a (act s b t) := by
  exact (congrArg (v s) (comp_table s a b (2^t))).trans
    (act_spec s a (table s b (2^t)))

theorem act_intertwine (s a b t : Nat) :
    act s (table s a b) (act s a t) = act s a (act s b t) := by
  simp only [act_eq_canonical, table_mul]
  exact FiniteTable.act_application tables s a b t

theorem fix_lift {s b u : Nat} (h : u ≤ s) (hf : Fix s b u) (a : Nat) :
    Fix s (table s a b) (act s a u) := by
  apply (fix_iff (act_le ..) _).mpr
  rw [act_spec]
  exact act_mono ((fix_iff h b).mp hf)

theorem fixed_initial {s a t : Nat} (ht : t < s) (he : act s a t = t) : Fix s a (t+1) := by
  induction t with
  | zero =>
    intro i hi
    rwa [show i = 0 by omega]
  | succ t ih =>
    have prior : act s a t = t := by
      have step := FiniteTable.act_strict_below_cap tables s a t (t+1)
        (Nat.lt_succ_self t) (by rw [← act_eq_canonical, he]; exact ht)
      rw [← act_eq_canonical, ← act_eq_canonical, he] at step
      exact Nat.le_antisymm (Nat.le_of_lt_succ step) (act_ge (by omega) a)
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · exact he
    · exact ih (by omega) prior i lt

end Laver

