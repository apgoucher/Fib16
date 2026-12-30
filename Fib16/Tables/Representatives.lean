import Fib16.Tables.Rigidity

/-!
# Representatives and forced binary digits

The representative argument comes from Beren's Rush16 and the AstraMath
Busy Beaver project. We prove its digit bound one bit at a time. At each
order the truncated row reads that very order, so deciding the next bit
requires only composition with a single power of two.
-/

set_option autoImplicit false

namespace Astra.Sharp
open Laver Astra.Table

/-- A representative agrees with the given row below the cutoff and reads
at most the cutoff at the specified input. -/
def Rep (s A r k : Nat) : Prop :=
  ∃ D, C s k D A ∧ act s D r ≤ k

/-- Move a representative through one application inside a composite. -/
theorem rep_step {s E W T r k z : Nat} (hk : k < s) (h : Rep s (comp s E W) r k)
    (hz : z < r) (hT : act s T z ≤ r) :
    Rep s (comp s E (table s W T)) (act s W z) k := by
  obtain ⟨D, agree, bound⟩ := h
  have visible := strictAt D hz (Nat.lt_of_le_of_lt bound hk)
  have same := agree.read (Nat.lt_of_lt_of_le visible bound)
  rw [act_comp] at same
  refine ⟨comp s (table s D T) E, ?_, ?_⟩
  · have c := (agree.appRight T).compRight E
    rw [comp_table, comp_intertwine] at c
    exact c
  · rw [act_comp, ← same, act_intertwine]
    exact Nat.le_trans (act_mono hT) bound

/-- For a row with at most t bits reading t, setting bit t raises the
reading by exactly one. It suffices to see one bit past the result. -/
private theorem raiseReading {m a t z : Nat} (room : t+2 ≤ m)
    (small : a < 2^t) (read : act m a z = t) :
    act m (2^t + a) z = t+1 := by
  have add := gap_prefix (Nat.lt_succ_self t) (Nat.succ_pos a) small
  rw [Nat.pow_succ, show 2^t * 2 - 2^t = 2^t by omega] at add
  have index : comp (t+2) (2^t) a = 2^t + a := by
    have width : 2^(t+2) = 2^t * 4 := Nat.pow_add 2 t 2
    unfold comp
    rw [add,
      show 2^t + (a+1) + (2^(t+2) - 1) = 2^t + a + 2^(t+2) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have clipped := act_clip room (2^t + a) z
  rw [← index, act_comp, act_clip room a, read, Nat.min_eq_right (by omega),
    move_pow (by omega), index] at clipped
  omega

private theorem truncate {m D t : Nat} (lt : t < m)
    (eq : D % 2^(t+1) = D % 2^t) : C m (t+1) D (D % 2^t) := by
  unfold C
  rw [Nat.min_eq_right lt, ← eq, Nat.mod_mod]

/-- Two congruent rows that read k and y at the same input, with k < y
visible, force all digits k through y−1 of the second row to be one. -/
theorem bitfill {m U D z k y : Nat} (hU : act m U z = k) (hk : k < y)
    (hD : act m D z = y) (hy : y < m) (hc : C m k D U) :
    2^y - 2^k ≤ D % 2^y := by
  have km := Nat.lt_trans hk hy
  have low : D % 2^k = U % 2^k := by
    unfold C at hc
    rwa [Nat.min_eq_right (Nat.le_of_lt km)] at hc
  have base : act m (D % 2^k) z = k := by
    have clear := clearBit (Nat.lt_of_le_of_lt (Nat.le_of_eq hU) km)
    rw [hU] at clear
    have start := truncate (D := U) km ((Nat.mod_eq_of_lt clear).symm.trans
      (Nat.mod_mod_of_dvd U (Nat.pow_dvd_pow 2 (Nat.le_succ k))))
    rw [low, ← start.read (x := z) (by rw [hU]; omega), hU]
  have chain (t : Nat) (kt : k ≤ t) (ty : t ≤ y) :
      act m (D % 2^t) z = t ∧ 2^t ≤ 2^k + D % 2^t := by
    induction kt with
    | refl => exact ⟨base, Nat.le_add_right ..⟩
    | @step t _ ih =>
      obtain ⟨read, size⟩ := ih (Nat.le_of_succ_le ty)
      have next : D % 2^(t+1) = 2^t + D % 2^t := by
        rcases Nat.mod_two_eq_zero_or_one (D / 2^t) with off | on
        · have agree := truncate (D := D) (show t < m by omega)
            (by rw [Nat.pow_succ, Nat.mod_mul, off, Nat.mul_zero, Nat.add_zero])
          have impossible := agree.symm.read (x := z) (by rw [read]; omega)
          rw [read, hD] at impossible
          omega
        · rw [Nat.pow_succ, Nat.mod_mul, on, Nat.mul_one, Nat.add_comm]
      rw [next]
      exact ⟨raiseReading (by omega) (Nat.mod_lt _ (Nat.two_pow_pos _)) read,
        by rw [Nat.pow_succ]; omega⟩
  have := (chain y (Nat.le_of_lt hk) (Nat.le_refl y)).2
  omega

end Astra.Sharp
