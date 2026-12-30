import Fib16.Tables.Congruence

/-! The ordinary-table calculation before the short mixed rows in Appendix F of Paper/Fib16.tex. -/

set_option autoImplicit false
namespace Fib16
open Laver Astra Astra.Table

/-- At order k, valuation five and a zero at 32 force the final counting row
of length 32. We need its entry at column six. -/
theorem lastRowSix {s k g : Nat} (hs : k ≤ s) (hk : 7 ≤ k)
    (hv : v s g = 5) (hg : k ≤ act s g 5) :
    table s g 6 % 2^k = 2^k - 26 := by
  have vg : v k g = 5 := by rw [v_clip hs, hv]; omega
  have g4 : act k g 4 = 4 := act_fix_below k g 4 (by omega)
  have g5 : act k g 5 = k := by rw [act_clip hs]; omega
  have dg : 2^4 ∣ g := (le_v (by omega : 4 ≤ k) g).mp (by omega)
  have step (i : Nat) (hi : 0 < i) (lo : i < 32) :
      table k g (i+1) = (table k g i + 1) % 2^k := by
    have big : 5 ≤ act k i 4 := by
      have fit := act_ge (by omega : 4 ≤ k) i
      apply Classical.byContradiction
      intro bad
      have fixed := fixed_initial (by omega : 4 < k) (show act k i 4 = 4 by omega)
      have at5 : 5 ≤ v k i := (fix_iff (by omega : 5 ≤ k) i).mp fixed
      have div : 32 ∣ i := (le_v (by omega : 5 ≤ k) i).mp at5
      exact Nat.not_le_of_lt lo (Nat.le_of_dvd hi div)
    have high : k ≤ act k (table k g i) 4 := by
      have eq := act_intertwine k g i 4
      rw [g4] at eq
      rw [eq]
      exact Nat.le_trans (Nat.le_of_eq g5.symm) (act_mono big)
    have per : rowPeriod k (table k g i) ∣ g :=
      Nat.dvd_trans ((v_table (Nat.le_refl k) _ (2^4)).mp high) dg
    have sh := (shift_iff _ _ _).mpr per 1 (by decide)
    rw [table_step, Nat.add_comm g 1, sh, table_one]
  have count (i : Nat) (hi : 0 < i) (lo : i ≤ 32) :
      table k g i = (g+i) % 2^k := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases iz : i = 0
      · subst i; exact table_one _ _
      rw [step i (by omega) (by omega), ih (by omega) (by omega),
          Nat.mod_add_mod, Nat.add_assoc]
  have zero : table k g 32 = 0 := (zero_iff ..).mpr ((v_table hs g (2^5)).mp hg)
  have size : 128 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have top : g % 2^k + 32 = 2^k := by
    rw [count 32 (by decide) (by decide), ← Nat.mod_add_mod] at zero
    have bound := Nat.mod_lt g (Nat.two_pow_pos k)
    exact (residue_twice (by omega) zero).resolve_left (by omega)
  rw [project hs, count 6 (by decide) (by decide), ← Nat.mod_add_mod,
    Nat.mod_eq_of_lt (by omega : g % 2^k + 6 < 2^k)]
  omega

end Fib16
