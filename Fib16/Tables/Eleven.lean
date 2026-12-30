import Fib16.Tables.Digits

/-!
# Row 242 in the table of order eleven

The two digit tests make the recurrence advance by one inside short
intervals. In row 240 every sixteenth value lies on a multiple of 256.
Left distributivity then reduces the requested product to column 64.
-/
set_option autoImplicit false
namespace Astra
open Laver Astra.Table

private theorem reduce11 {a p : Nat} (zero : table 11 a p = 0) (b : Nat) :
    table 11 a (b%p) = table 11 a b :=
  Laver.reduce (Nat.mod_lt _ (Nat.two_pow_pos _)) zero b

private theorem period11 {x k : Nat} (cap : act 17 x k = 17) :
    table 11 x (2^k) = 0 := by
  rw [zero_iff, ← v_table (by decide : 11 ≤ 17)]
  change 11 ≤ act 17 x k
  rw [cap]
  decide

/-- The intermediate rows at 256*i+j for 0<j<256 have zero column
256 when i>0. This reduces column 256*i+1 to column one throughout. -/
private theorem step256 (i j : Nat) (hi : i < 8) (lo : 0 < j) (hj : j < 256) :
    table 11 (256*i) j = 256*i+j := by
  by_cases z : i = 0
  · subst i
    rw [Nat.mul_zero, Nat.zero_add, table_zero, Nat.mod_eq_of_lt (by omega)]
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : j = 0
    · subst j
      rw [table_one, Nat.mod_eq_of_lt (by omega)]
    have p : table 11 (256*i+j) 256 = 0 :=
      period11 (k := 8) (digitEight (by omega) (by omega))
    rw [table_step, ih (by omega) (by omega), ← reduce11 p,
        show (256*i+1)%256 = 1 by omega, table_one, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem period16 {x : Nat} (lo : 16 ≤ x) (hi : x < 2048)
    (pos : 0 < x%16) (small : x%16 < 15) : table 11 x 16 = 0 :=
  period11 (k := 4) (digitSmall (by omega) pos small)

/-- At the last row of each interval, adding one produces a multiple of
256. The image of zero is at least eight, leaving room for at most three
strict increases before reaching the cap. -/
private theorem period8 (i : Nat) : table 11 (256*i+255) 8 = 0 := by
  let x := 256*i+255
  have first : 8 ≤ act 11 x 0 := by
    change 8 ≤ v 11 (table 11 (256*i+255) 1)
    rw [table_one, le_v (by decide : 8 ≤ 11), Nat.dvd_iff_mod_eq_zero]
    omega
  rw [zero_iff, ← v_table (Nat.le_refl 11)]
  change 11 ≤ act 11 x 3
  apply Nat.le_of_not_gt
  intro h
  have := distance (Nat.zero_le _) h
  omega

private theorem inside240 {i : Nat} (hi : i < 8) (start : table 11 240 (16*i) = 256*i)
    (j : Nat) (lo : 0 < j) (hj : j < 16) :
    table 11 240 (16*i+j) = 256*i+240+j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [← Nat.add_assoc, table_step]
    by_cases h : j = 0
    · subst j
      rw [Nat.add_zero, start, step256 i 241 hi (by decide) (by decide)]
    have p : table 11 (256*i+240+j) 16 = 0 :=
      period16 (by omega) (by omega) (by omega) (by omega)
    rw [ih (by omega) (by omega), ← reduce11 p, show (240+1)%16 = 1 by decide,
        table_one, Nat.mod_eq_of_lt (by omega)]
    omega

theorem add240 (i : Nat) (lo : 0 < i) (hi : i < 16) : table 11 240 i = 240+i := by
  have first : table 11 240 (16*0) = 256*0 := table_col_zero 11 240
  simpa only [Nat.mul_zero, Nat.zero_add] using
    inside240 (by decide : 0 < 8) first i lo hi

theorem blocks240 (i : Nat) (hi : i ≤ 8) :
    table 11 240 (16*i) = 256*i % 2048 := by
  induction i with
  | zero => exact table_col_zero 11 240
  | succ i ih =>
    have start := ih (by omega)
    rw [Nat.mod_eq_of_lt (by omega)] at start
    have prev : table 11 240 (16*i+15) = 256*i+255 := by
      rw [inside240 (by omega) start 15 (by decide) (by decide)]
    rw [show 16*(i+1) = 16*i+15+1 by omega, table_step, prev, ← reduce11 (period8 i),
        show (240+1)%8 = 1 by decide, table_one, show 256*i+255+1 = 256*(i+1) by omega]

/-- Left distributivity equates 240 * (2 * 8) to 242 * 248.
The two columns reduce modulo 128 and 16 respectively. -/
theorem row242 : table 11 242 8 = 1024 := by
  have a : table 11 240 2 = 242 := add240 2 (by decide) (by decide)
  have b : table 11 240 8 = 248 := add240 8 (by decide) (by decide)
  have c : table 11 240 64 = 1024 := blocks240 4 (by decide)
  have p : table 11 240 (2^7) = 0 := blocks240 8 (by decide)
  have q : table 11 242 16 = 0 := period16 (by decide) (by decide) (by decide) (by decide)
  have low : table 7 2 8 = 64 := by
    rw [← project (by decide : 7 ≤ 9), Small.exactLookup _ _ (by decide)]
    decide +kernel
  have eq := ld 11 240 2 8
  rw [a, b, ← reduce11 q 248, show 248%16 = 8 by decide, ← reduce11 p,
      project (by decide : 7 ≤ 11), low, c] at eq
  exact eq.symm

end Astra
