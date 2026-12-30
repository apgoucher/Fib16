import Fib16.Tables.Basic

/-!
# Row periods

Search columns 1 through the table width. The first positive zero of
the canonical table lies in this interval, so the search always succeeds.
Transport the period laws for finite tables along `table_mul`.
-/

set_option autoImplicit false
namespace Laver

def rowPeriod (s a : Nat) : Nat :=
  ((List.range' 1 (2^s)).find? (fun i => table s a i == 0)).getD 0

def period (s : Nat) : Nat := rowPeriod s 1

private theorem canonicalPeriod (s a : Nat) :
    (Fib16.tables s).FirstZero a (rowPeriod s a) := by
  let T := Fib16.tables s
  obtain ⟨p, hp⟩ := T.exists_firstZero a
  have bound := Nat.le_of_dvd (Nat.two_pow_pos s) (T.firstZero_dvd_size hp)
  have found : (List.range' 1 (2^s)).find? (fun i => table s a i == 0) = some p := by
    apply List.find?_range'_eq_some.mpr
    refine ⟨?_, List.mem_range'_1.mpr ⟨hp.1, by omega⟩, ?_⟩
    · exact beq_iff_eq.mpr ((table_mul s a p).trans hp.2.1)
    · intro i lo hi
      have ne : table s a i ≠ 0 := fun z => hp.2.2 i lo hi ((table_mul s a i).symm.trans z)
      simp [ne]
  rw [rowPeriod, found]
  exact hp

/-- The period really is the least positive zero column in the row
used by the machine. These facts expose the canonical certificate on
natural numbers, with the particular period fixed by the search. -/
structure RowCertificate (s a : Nat) : Prop where
  pos : 0 < rowPeriod s a
  at_p : table s a (rowPeriod s a) = 0
  before : ∀ i, 0 < i → i < rowPeriod s a → table s a i ≠ 0

theorem period_spec (s a : Nat) : RowCertificate s a := by
  have h := canonicalPeriod s a
  exact ⟨h.1, (table_mul s a _).trans h.2.1,
    fun i lo hi z => h.2.2 i lo hi ((table_mul s a i).symm.trans z)⟩

theorem rowPeriod_power (s a : Nat) : ∃ r, r ≤ s ∧ rowPeriod s a = 2^r :=
  Fib16.FiniteTable.period_is_power_two Fib16.tables s a _ (canonicalPeriod s a)

theorem zero_iff (s a i : Nat) : table s a i = 0 ↔ rowPeriod s a ∣ i := by
  rw [table_mul, (Fib16.tables s).firstZero_iff_mod (canonicalPeriod s a),
    Nat.dvd_iff_mod_eq_zero]

theorem rowPeriod_dvd (s a : Nat) : rowPeriod s a ∣ 2^s :=
  (Fib16.tables s).firstZero_dvd_size (canonicalPeriod s a)

theorem rowPeriod_double (s a : Nat) :
    rowPeriod (s+1) a = rowPeriod s a ∨ rowPeriod (s+1) a = rowPeriod s a * 2 := by
  rw [Nat.mul_comm (rowPeriod s a) 2]
  exact Fib16.FiniteTable.period_stays_or_doubles (Fib16.tables (s+1))
    (Fib16.tables s) (canonicalPeriod (s+1) a) (canonicalPeriod s a)

/-- A period of the row with its initial zero column omitted. -/
def Shift (f : Nat → Nat) (p : Nat) := ∀ i, 0 < i → f (i+p) = f i

theorem shift_iff (s a p : Nat) : Shift (table s a) p ↔ rowPeriod s a ∣ p := by
  constructor
  · intro sh
    have h := period_spec s a
    apply (Nat.dvd_add_iff_right (Nat.dvd_refl (rowPeriod s a))).mpr
    exact (zero_iff s a _).mp ((sh _ h.pos).trans h.at_p)
  · intro dvd i _
    have z := (zero_iff s a p).mpr dvd
    rw [table_mul] at z
    rw [Nat.add_comm, table_mul, table_mul, (Fib16.tables s).periodic_of_zero z]

theorem least_shift (s a : Nat) :
    0 < rowPeriod s a ∧ Shift (table s a) (rowPeriod s a) ∧
      ∀ p, 0 < p → Shift (table s a) p → rowPeriod s a ≤ p := by
  simp only [shift_iff]
  exact ⟨(period_spec s a).pos, Nat.dvd_refl _, fun _ hp h => Nat.le_of_dvd hp h⟩

theorem rowPeriod_lt {s a : Nat} (h : a % 2^s ≠ 0) : rowPeriod s a < 2^s := by
  have hp : (Fib16.tables s).FirstZero (a % 2^s) (rowPeriod s a) := by
    unfold Fib16.FiniteTable.FirstZero
    simp only [Fib16.FiniteTable.mul_mod_left]
    exact canonicalPeriod s a
  have := (Fib16.tables s).period_bound (Nat.mod_lt a (Nat.two_pow_pos s)) hp
  omega

end Laver
