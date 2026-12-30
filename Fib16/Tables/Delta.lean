import Fib16.Tables.Digits

/-!
# The fourth index of row 14

Following Beren's Rush16 calculation with AstraMath, build the multiples
of 16 and 256 in rows 15 and 255 from the short periods between them.
Row 14 reaches 255 at column 3. Its next value has valuation 8 because
the multiplier 15 is odd, so the action law gives the desired index.
-/
set_option autoImplicit false

namespace Astra
open Laver Astra.Table

/-- At each internal point of the interval from x to x+n+1, the shift x
reduces the right operand x+1 to column 1. Thus we advance one at a time. -/
private theorem walk {s x n : Nat}
    (step : ∀ t, 1 ≤ t → t ≤ n → rowPeriod s (x+t) ∣ x) :
    table s x (n+1) = (x+(n+1)) % 2^s := by
  induction n with
  | zero => exact table_one s x
  | succ n ih =>
    have h := (shift_iff s (x+(n+1)) x).mpr (step (n+1) (by omega) (by omega))
    rw [table_step, ih (fun t lo hi => step t lo (by omega)), table_mod_left,
        Nat.add_comm x 1, h 1 (by decide), table_one, Nat.add_assoc]

/-- To count in strides of a+1 along row a, it suffices to control the
periods in the gaps between consecutive positive multiples of a+1. -/
private theorem stride {s a n : Nat}
    (gap : ∀ i, 1 ≤ i → i ≤ n → ∀ t, 1 ≤ t → t ≤ a →
      rowPeriod s ((a+1)*i+t) ∣ a+1) :
    table s a (n+1) = ((a+1)*(n+1)) % 2^s := by
  induction n with
  | zero => simpa only [Nat.zero_add, Nat.mul_one] using table_one s a
  | succ n ih =>
    rw [table_step, ih (fun i lo hi => gap i lo (by omega)), table_mod_left,
        Nat.mul_succ (a+1) (n+1)]
    exact walk fun t lo hi =>
      Nat.dvd_trans (gap (n+1) (by omega) (by omega) t lo hi) (Nat.dvd_mul_right _ _)

private theorem periodAt {a k : Nat} (h : act 17 a k = 17) : rowPeriod 17 a ∣ 2^k :=
  (v_table (Nat.le_refl 17) a (2^k)).mp (Nat.le_of_eq h.symm)

theorem fifteen15 : table 17 15 15 = 240 := by
  apply stride (s := 17) (a := 15) (n := 14)
  intro i lo hi t first last
  exact periodAt (k := 4) (digitFour (by omega) (by omega) (by omega) (by omega))

private theorem fullStride : table 17 255 256 = 65536 := by
  apply stride (s := 17) (a := 255) (n := 255)
  intro i lo hi t first last
  exact periodAt (k := 8) (digitEight (by omega) (by omega))

private theorem thirdColumn : table 17 14 3 = 255 := by
  have start : table 17 14 1 = 15 := table_one 17 14
  have second : table 17 14 2 = 240 := by
    rw [table_step 17 14 1, start]
    exact fifteen15
  rw [table_step 17 14 2, second]
  exact addFifteen (x := 240) (by decide) (by decide)

private theorem secondIndex : act 17 14 2 = 8 := by
  have odd : v 17 15 = 0 := by
    have no : ¬ 1 ≤ v 17 15 := by rw [le_v (by decide)]; decide
    omega
  change v 17 (table 17 14 (3+1)) = 8
  rw [table_step, thirdColumn, act_spec, odd, act, Nat.pow_zero, table_one, v_mod]
  exact v_pow (by decide : 8 ≤ 17)

theorem delta {s : Nat} (h : 17 ≤ s) : act s 14 4 = 16 := by
  have high : act 17 255 8 = 16 := by
    change v 17 (table 17 255 256) = 16
    rw [fullStride]
    exact v_pow (by decide : 16 ≤ 17)
  have link := appRead 17 14 3 2 secondIndex (low (by decide : 9 ≤ 17)).j3_2
  rw [thirdColumn, high, act_clip h 14 4] at link
  omega

end Astra
