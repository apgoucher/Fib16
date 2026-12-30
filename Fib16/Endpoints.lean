import Fib16.Tables.Actions

/-! Counting at the endpoints of the last two blocks. See Appendix F of Paper/Fib16.tex. -/
set_option autoImplicit false
namespace Fib16.Short

open Laver

private def liftTop (D x : Nat) : Nat :=
  if x = 0 then 0 else 3 * D + x

private theorem ordinaryHalf {D k x : Nat} (hk : D = 2^k)
    (hx : 0 < x) (h : x < 2 * D) : op (2 * D) x D = 0 := by
  have hw : 2^(k+1) = 2 * D := by rw [hk, Nat.pow_succ, Nat.mul_comm]
  have hm : x % 2^(k+1) = x := Nat.mod_eq_of_lt (by omega)
  have hl := rowPeriod_lt (s := k+1) (a := x) (by omega)
  obtain ⟨r, _, hr⟩ := rowPeriod_power (k+1) x
  have hrk : r ≤ k := by
    have he : r ≠ k+1 := by intro eq; rw [eq] at hr; omega
    omega
  have hz : table (k+1) x D = 0 := by
    rw [zero_iff, hr, hk]
    exact Nat.pow_dvd_pow _ hrk
  unfold table at hz
  rwa [hm, hw] at hz

private theorem liftSucc {D x : Nat} (h : x < 2 * D) :
    (3 * D + x + 1) % (5 * D) = liftTop D ((x+1) % (2 * D)) := by
  unfold liftTop
  by_cases he : x + 1 = 2 * D
  · rw [show 3 * D + x + 1 = 5 * D by omega, he]
    simp
  rw [Nat.mod_eq_of_lt (show x+1 < 2*D by omega),
      Nat.mod_eq_of_lt (show 3*D+x+1 < 5*D by omega), ite_eq_right (by omega)]
  omega

private theorem topTranslate {D k : Nat} (hk : D = 2^k) :
    ∀ x, x < 2*D → 0 < x → ∀ b,
      op (5 * D) (3 * D + x) b = liftTop D (op (2 * D) x b) := by
  have hd : 0 < D := by rw [hk]; exact Nat.two_pow_pos _
  refine down (d := 2*D) (by omega)
    (P := fun x => 0 < x → ∀ b,
      op (5 * D) (3 * D + x) b = liftTop D (op (2 * D) x b))
    (by omega) ?_
  intro x hx h ix _ b
  induction b with
  | zero => simp [liftTop]
  | succ b ih =>
    rw [op_step (show 3*D+x < 5*D by omega), ih, op_step h b]
    rcases op_rise h b with hz | hy
    · rw [hz, show liftTop D 0 = 0 by simp [liftTop], op_zero, op_zero]
      exact liftSucc h
    have hlt := op_lt (show 0 < 2 * D by omega) x b
    have hp := ordinaryHalf hk (show 0 < op (2*D) x b by omega) hlt
    rw [show liftTop D (op (2*D) x b) = 3*D + op (2*D) x b by
          exact ite_eq_right (by omega),
        ix _ hlt (.inr hy) (by omega),
        show 3*D+x+1 = D+(D+(D+(x+1))) by omega,
        restart hlt hp, restart hlt hp, restart hlt hp]

theorem highZero {D k z : Nat} (hk : D = 2^k)
    (lo : 3*D < z) (hi : z < 5*D) : op (5*D) z D = 0 := by
  have hx : z - 3*D < 2*D := by omega
  have pos : 0 < z - 3*D := by omega
  have h := topTranslate hk _ hx pos D
  rw [ordinaryHalf hk pos hx, show 3*D+(z-3*D) = z by omega] at h
  simpa [liftTop] using h

theorem highIncrement {D k z a : Nat} (hk : D = 2^k)
    (lo : 3*D < z) (hi : z < 5*D) (ha : D ∣ a) :
    op (5*D) z (a+1) = (z+1) % (5*D) := by
  have hz := highZero hk lo hi
  rw [← reduce hi hz (a+1), Nat.add_mod, Nat.mod_eq_zero_of_dvd ha,
      Nat.zero_add, Nat.mod_mod, reduce hi hz, op_one hi]

private theorem countSegment {D k a e h : Nat} (hk : D = 2^k)
    (ha : a < 5*D) (hm : D ∣ a) (he : 3*D ≤ e)
    (first : op (5*D) a (h+1) = (e+1) % (5*D)) :
    ∀ b, 0 < b → e + b ≤ 5*D → op (5*D) a (h+b) = (e+b) % (5*D) := by
  intro b
  induction b with
  | zero => omega
  | succ b ih =>
    intro _ hb
    by_cases hz : b = 0
    · subst b
      exact first
    rw [← Nat.add_assoc h b, op_step ha (h+b), ih (by omega) (by omega),
        Nat.mod_eq_of_lt (show e+b < 5*D by omega),
        highIncrement hk (by omega) (by omega) hm, Nat.add_assoc]

private theorem endCount {D k a p : Nat} (hk : D = 2^k)
    (ha : a < 5*D) (hm : D ∣ a) (he : 3*D ≤ a) (hp : a+p = 5*D) (b : Nat) :
    op (5*D) a b = if b % p = 0 then 0 else a + b % p := by
  have hs : ∀ i, 0 < i → a + i ≤ 5*D → op (5*D) a i = (a+i) % (5*D) := by
    simpa only [Nat.zero_add] using
      countSegment (h := 0) hk ha hm he (op_one ha)
  have hz : op (5*D) a p = 0 := by
    rw [hs _ (by omega) (by omega), hp, Nat.mod_self]
  have hlt := Nat.mod_lt b (show 0 < p by omega)
  rw [← reduce ha hz b]
  split
  · rename_i h
    rw [h, op_col_zero]
  · rw [hs _ (by omega) (by omega),
        Nat.mod_eq_of_lt (show a + b % p < 5*D by omega)]

theorem endThree {D k : Nat} (hk : D = 2^k) (a : Nat) :
    op (5*D) (3*D) a = if a % (2*D) = 0 then 0 else 3*D + a % (2*D) := by
  have hd : 0 < D := by rw [hk]; exact Nat.two_pow_pos _
  exact endCount hk (by omega) (Nat.dvd_mul_left _ _) (by omega) (by omega) a

theorem endFour {D k : Nat} (hk : D = 2^k) (a : Nat) :
    op (5*D) (4*D) a = if a % D = 0 then 0 else 4*D + a % D := by
  have hd : 0 < D := by rw [hk]; exact Nat.two_pow_pos _
  exact endCount hk (by omega) (Nat.dvd_mul_left _ _) (by omega) (by omega) a

theorem endTwoCases {D k : Nat} (hk : D = 2^k) :
    op (5*D) (2*D) D = 0 ∨ op (5*D) (2*D) D = 3*D ∨
      op (5*D) (2*D) D = 4*D := by
  have hd : 0 < D := by rw [hk]; exact Nat.two_pow_pos _
  have ha : 2*D < 5*D := by omega
  have hz : op (5*D) (2*D) D % D = 0 := by
    rw [projection hd (by omega) (Nat.dvd_mul_left _ _)
        (show Regular D by rw [hk]; exact regular k) _ ha,
        Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left _ _), op_zero, Nat.mod_self]
  have hl := op_lt (show 0 < 5 * D by omega) (2*D) D
  rcases op_rise ha D with h|h
  · exact .inl h
  right
  by_cases he : 4*D ≤ op (5*D) (2*D) D
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)] at hz
    omega
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega)] at hz
  have := residue_twice (by omega) hz
  omega

theorem endTwoNext {D k : Nat} (hk : D = 2^k) (hne : op (5*D) (2*D) D ≠ 0)
    {b : Nat} (hb : b ≤ D) :
    op (5*D) (2*D) (D+b) = (op (5*D) (2*D) D + b) % (5*D) := by
  have hd : 0 < D := by rw [hk]; exact Nat.two_pow_pos _
  have ha : 2*D < 5*D := by omega
  have he := (endTwoCases hk).resolve_left hne
  by_cases hz : b = 0
  · rw [hz, Nat.add_zero, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  apply countSegment hk ha (Nat.dvd_mul_left _ _) (by omega) _ b (by omega) (by omega)
  rw [op_step ha D]
  rcases he with h|h
  · rw [h, endThree hk, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (show 1 < 2*D by omega), ite_eq_right (by decide : 1 ≠ 0),
        Nat.mod_eq_of_lt (show 3*D+1 < 5*D by omega)]
  · rw [h]
    exact highIncrement hk (by omega) (by omega) (Nat.dvd_mul_left _ _)

end Fib16.Short
