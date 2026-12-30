import Fib16.Tables.Actions

/-!
The row restart test used in Beren's Rush16 and the AstraMath
RushSharp argument. We derive both four-entry segments from one
lemma about zero columns of the three intervening rows.
-/

set_option autoImplicit false
namespace Astra.Sharp
open Laver

/-- If each of the next three rows vanishes at column n, then row n
counts up to n+4 in its first four positive columns. -/
private theorem countFour {s μ : Nat} (le : μ ≤ s) (n k : Nat) (col : n = 2^k)
    (room : n+4 < 2^μ)
    (a : μ ≤ act s (n+1) k) (b : μ ≤ act s (n+2) k) (c : μ ≤ act s (n+3) k) :
    table μ n 4 = n+4 := by
  have move (i : Nat) (hi : i ≤ 3) (v : μ ≤ act s (n+i) k)
      (prev : table μ n i = n+i) : table μ n (i+1) = n+(i+1) := by
    have z : table μ (n+i) n = 0 := by
      apply (zero_iff ..).mpr
      exact col.symm ▸ (v_table le (n+i) (2^k)).mp v
    rw [table_step, prev, table_step, z, table_zero, Nat.mod_eq_of_lt (by omega), Nat.add_assoc]
  have start : table μ n 1 = n+1 := (table_one ..).trans (Nat.mod_eq_of_lt (by omega))
  exact move 3 (by decide) c (move 2 (by decide) b (move 1 (by decide) a start))

theorem twelve {s μ : Nat} (hμs : μ ≤ s) (h4 : 4 ≤ μ)
    (g5 : μ ≤ act s 5 2) (g6 : μ ≤ act s 6 2) (g7 : μ ≤ act s 7 2)
    (g9 : μ ≤ act s 9 3) (g10 : μ ≤ act s 10 3) (g11 : μ ≤ act s 11 3) :
    table μ 1 2 = 12 := by
  have room : 16 ≤ 2^μ := Nat.pow_le_pow_right (by decide : 0 < 2) h4
  have next (i : Nat) (hi : i ≤ 3) : table μ i 2 = table μ (i+1) (i+1) := by
    rw [table_step μ i 1, table_one, Nat.mod_eq_of_lt (by omega)]
  have four : table μ 4 4 = 8 := countFour hμs 4 2 rfl (by omega) g5 g6 g7
  calc
    _ = table μ 2 2 := next 1 (by decide)
    _ = table μ 3 3 := next 2 (by decide)
    _ = table μ 8 4 := by rw [table_step μ 3 2, next 3 (by decide), four]
    _ = 12 := countFour hμs 8 3 rfl (by omega) g9 g10 g11

end Astra.Sharp
