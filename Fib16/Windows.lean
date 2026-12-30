import Fib16.Endpoints

/-! The two short windows in row 2D and the one in row D.
The inputs come from the individual blocks of Appendix F of Paper/Fib16.tex. -/

set_option autoImplicit false

namespace Fib16.Short

open Laver

def S (D : Nat) : Prop :=
  ∀ j : Nat, j = 1 ∨ j = 2 → ∃ m : Nat, (m = 4 ∨ m = 5) ∧
    op (5*D) (3*D-48) (j*D+1) = m*D-47

def Inc (D i : Nat) : Prop :=
  ∀ r : Nat, 1 ≤ r → r ≤ 48 → op (5*D) (i*D-r) 64 = 0

def Win (D i j m : Nat) : Prop :=
  ∀ r : Nat, r ≤ 47 → op (5*D) (i*D) (j*D-r) = (m*D-r) % (5*D)

variable {D k i j : Nat}

private theorem atLeast64 (hk : D = 2^k) (hk6 : 6 ≤ k) : 64 ≤ D := by
  rw [hk]
  exact Nat.pow_le_pow_right (show 0 < (2 : Nat) by decide) hk6

private theorem start48 (hk : D = 2^k) (hk6 : 6 ≤ k) (hj : j = 1 ∨ j = 2) :
    ∃ m, ((m = 2 ∧ j = 1) ∨ m = 3 ∨ m = 4 ∨ m = 5) ∧
      op (5*D) (j*D) (D-48) = m*D-48 := by
  have hl := atLeast64 hk hk6
  have hd : 0 < D := by omega
  have ha : j*D < 5*D := by rcases hj with rfl|rfl <;> omega
  let x := op (5*D) (j*D) (D-48)
  have hx : x % D = D-48 := by
    unfold x
    rw [projection hd (by omega) (Nat.dvd_mul_left _ _)
        (show Regular D by rw [hk]; exact regular k) _ ha,
        Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left _ _), op_zero, Nat.mod_eq_of_lt (by omega)]
  have hn : x ≠ 0 := by intro eq; rw [eq, Nat.zero_mod] at hx; omega
  have hgt : j*D < x := (op_rise ha _).resolve_left hn
  have lt : x < 5 * D := op_lt (by omega) _ _
  have qlt : x / D < 5 := (Nat.div_lt_iff_lt_mul hd).mpr lt
  have qge : j ≤ x / D := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  refine ⟨x / D + 1, by omega, ?_⟩
  have e := Nat.mod_add_div x D
  rw [hx, Nat.mul_comm D] at e
  rw [Nat.succ_mul (x / D) D]
  change x = _
  omega

private theorem incrementAt (hk : D = 2^k) (hk6 : 6 ≤ k)
    (hi : i = 2 ∨ i = 4 ∨ i = 5) (hinc : Inc D i)
    (j r : Nat) (hr : 1 ≤ r) (hr' : r ≤ 48) :
    op (5*D) (i*D-r) (j*D+1) = (i*D-r+1) % (5*D) := by
  have hl := atLeast64 hk hk6
  have hlt : i * D - r < 5 * D := by rcases hi with rfl|rfl|rfl <;> omega
  have hw : 64 ∣ D := by rw [hk]; exact Nat.pow_dvd_pow 2 hk6
  have hm : 64 ∣ j*D := Nat.dvd_trans hw (Nat.dvd_mul_left _ _)
  have hz := hinc r hr hr'
  rw [← reduce hlt hz (j*D+1), Nat.add_mod, Nat.mod_eq_zero_of_dvd hm,
      Nat.zero_add, Nat.mod_mod, reduce hlt hz, op_one hlt]

private theorem from47 (hk : D = 2^k) (hk6 : 6 ≤ k)
    (hj : j = 1 ∨ j = 2) (hi : i = 2 ∨ i = 4 ∨ i = 5) (hinc : Inc D i)
    (init : op (5*D) (j*D) (D-47) = i*D-47) : Win D j 1 i := by
  have hl := atLeast64 hk hk6
  have lo : 64 ≤ i*D := by rcases hi with rfl|rfl|rfl <;> omega
  have up : i*D ≤ 5*D := by rcases hi with rfl|rfl|rfl <;> omega
  have hj' : j*D < 5*D := by rcases hj with rfl|rfl <;> omega
  have h : ∀ n : Nat, n ≤ 47 →
      op (5*D) (j*D) (D-47+n) = (i*D-47+n) % (5*D) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Nat.add_zero, Nat.add_zero, init, Nat.mod_eq_of_lt (by omega)]
    | succ n ih =>
      intro hn
      rw [← Nat.add_assoc, op_step hj', ih (by omega),
          Nat.mod_eq_of_lt (show i*D-47+n < 5*D by omega),
          show i*D-47+n = i*D-(47-n) by omega,
          incrementAt hk hk6 hi hinc j (47-n) (by omega) (by omega),
          show i*D-(47-n)+1 = i*D-47+(n+1) by omega]
  intro r hr
  rw [Nat.one_mul, show D-r = D-47+(47-r) by omega,
      h _ (by omega), show i*D-47+(47-r) = i*D-r by omega]

private theorem firstWindow (hk : D = 2^k) (hk6 : 6 ≤ k) (hj : j=1 ∨ j=2) (hS : S D)
    (h2 : j=1 → Inc D 2) (h4 : Inc D 4) (h5 : Inc D 5) :
    ∃ i, ((i=2 ∧ j=1) ∨ i=4 ∨ i=5) ∧ Win D j 1 i := by
  have hl := atLeast64 hk hk6
  have ha : j*D < 5*D := by rcases hj with rfl|rfl <;> omega
  obtain ⟨m,hm,eq⟩ := start48 hk hk6 hj
  have aux : ∀ i, (i=2 ∨ i=4 ∨ i=5) → Inc D i →
      op (5*D) (j*D) (D-48) = i*D-48 → Win D j 1 i := by
    intro i hi hinc init
    apply from47 hk hk6 hj hi hinc
    rw [show D-47 = D-48+1 by omega, op_step ha (D-48), init,
        incrementAt hk hk6 hi hinc j 48 (by decide) (by decide)]
    have hmn : 64 ≤ i*D := by rcases hi with rfl|rfl|rfl <;> omega
    have hmx : i*D ≤ 5*D := by rcases hi with rfl|rfl|rfl <;> omega
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rcases hm with ⟨rfl,hj1⟩|rfl|rfl|rfl
  · exact ⟨2, by omega, aux 2 (by omega) (h2 hj1) eq⟩
  · obtain ⟨y,hy,ey⟩ := hS j hj
    have hinc : Inc D y := by rcases hy with rfl|rfl; exact h4; exact h5
    refine ⟨y, by omega, from47 hk hk6 hj (by omega) hinc ?_⟩
    rw [show D-47 = D-48+1 by omega, op_step ha _, eq]
    exact ey
  · exact ⟨4, by omega, aux 4 (by omega) h4 eq⟩
  · exact ⟨5, by omega, aux 5 (by omega) h5 eq⟩

theorem twoWindow (hk : D = 2^k) (hk6 : 6 ≤ k) (hS : S D) (h4 : Inc D 4) (h5 : Inc D 5) :
    Win D 2 2 5 ∧ ∃ b, (b=4 ∨ b=5) ∧ Win D 2 1 b := by
  have hl := atLeast64 hk hk6
  obtain ⟨b,hb,w⟩ := firstWindow (j := 2) hk hk6 (by omega) hS (by intro h; omega) h4 h5
  have hb' : b=4 ∨ b=5 := by omega
  refine ⟨?_, b, hb', w⟩
  have e := w 0 (by decide)
  simp only [Nat.one_mul, Nat.sub_zero] at e
  intro r hr
  rw [show 2*D-r=D+(D-r) by omega]
  rcases hb' with rfl|rfl
  · rw [Nat.mod_eq_of_lt (show 4*D<5*D by omega)] at e
    rw [endTwoNext hk (by omega) (show D-r ≤ D by omega), e, show 4*D+(D-r)=5*D-r by omega]
  · rw [Nat.mod_self] at e
    rw [restart (by omega) e]
    simpa only [Nat.one_mul] using w r hr

theorem oneWindow (hk : D = 2^k) (hk6 : 6 ≤ k) (hS : S D) (h2 : Inc D 2)
    (h4 : Inc D 4) (h5 : Inc D 5) :
    ∃ a, (a=2 ∨ a=4 ∨ a=5) ∧ Win D 1 1 a := by
  obtain ⟨a,ha,w⟩ := firstWindow (j := 1) hk hk6 (by omega) hS (fun _ => h2) h4 h5
  exact ⟨a, by omega, w⟩

end Fib16.Short
