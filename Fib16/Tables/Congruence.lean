import Fib16.Tables.Actions

/-!
# Agreement of finite rows at a given resolution

The interface follows Beren's Rush16 work with AstraMath. The mathematical
arguments for congruence use hzyhhzy's *Laver Table Results*, including
the capped-action results in Fib16.FiniteActions. The proof for application over
composition uses the descending induction of Dougherty–Jech.

Here the change of resolution under left application follows by projecting
the outer row to the new resolution. At that level the old modulus is a
zero column, hence a period.
-/
set_option autoImplicit false

namespace Astra.Table
open Laver
variable {s r d a b c : Nat}

theorem strictAt (a : Nat) {i j : Nat} (h : i < j) (cap : act s a j < s) :
    act s a i < act s a j :=
  act_strict (Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt h)) cap) h

theorem v_clip {k s : Nat} (h : k ≤ s) (x : Nat) : v k x = min k (v s x) := by
  have same (i : Nat) (hi : i ≤ k) : i ≤ v k x ↔ i ≤ v s x :=
    (le_v hi x).trans (le_v (Nat.le_trans hi h) x).symm
  exact Nat.le_antisymm
    (Nat.le_min.mpr ⟨v_le k x, (same _ (v_le k x)).mp (Nat.le_refl _)⟩)
    ((same _ (Nat.min_le_left ..)).mpr (Nat.min_le_right ..))

theorem act_clip (h : r ≤ s) (a x : Nat) : act r a x = min r (act s a x) := by
  unfold act
  rw [← project h, v_mod, v_clip h]

theorem act_trim (s a d : Nat) : act s a (min s d) = act s a d := by
  rcases Nat.le_total s d with le | le
  · rw [Nat.min_eq_left le, act_top]
    exact Nat.le_antisymm (Nat.le_trans (Nat.le_of_eq (act_top s a).symm) (act_mono le)) (act_le ..)
  · rw [Nat.min_eq_right le]

theorem appRead (s a b i : Nat) {x y : Nat}
    (ha : act s a i = x) (hb : act s b i = y) :
    act s (table s a b) x = act s a y := by
  subst x y
  exact act_intertwine s a b i

/-- Rotate the pair (u,w) to (u*w,u). The product strictly increases
the first factor or resets it to zero. -/
private theorem rotate {s : Nat} (P : Nat → Nat → Prop)
    (unit : ∀ x, P 0 x)
    (advance : ∀ u w, P (table s u w) u → P u w) :
    ∀ u, u < 2^s → ∀ w, P u w :=
  down (Nat.two_pow_pos s) unit fun u _ hu ih w =>
    advance u w (ih _ (table_lt s u w) (table_rise hu w) u)

theorem app_comp (s a b c : Nat) :
    table s a (comp s b c) = comp s (table s a b) (table s a c) := by
  let f := table s a
  let P := fun u w => f (comp s u w) = comp s (f u) (f w)
  have unit (x : Nat) : P 0 x := by
    unfold P f
    simp only [(comp_zero s x).2, table_mod_right, table_col_zero,
      (comp_zero s (table s a x)).2, Nat.mod_eq_of_lt (table_lt s a x)]
  have rot (u w : Nat) (prev : P (table s u w) u) : P u w := by
    unfold P f at prev ⊢
    rwa [comp_intertwine, ld s a u w, comp_intertwine] at prev
  have done := rotate (s := s) P unit rot _ (Nat.mod_lt b (Nat.two_pow_pos s)) c
  simpa only [P, f, comp, table_mod_left, table_mod_right] using done

/-- Agreement on the low r bits available at level s. -/
def C (s r a b : Nat) : Prop := a % 2^(min s r) = b % 2^(min s r)

theorem C.refl (s r a : Nat) : C s r a a := Eq.refl _
theorem C.symm (h : C s r a b) : C s r b a := Eq.symm h

theorem C.lower (h : C s r a b) (e : d ≤ r) : C s d a b :=
  Fib16.FiniteTable.residue_agree_lower h
    (Nat.le_min.mpr ⟨Nat.min_le_left .., Nat.le_trans (Nat.min_le_right ..) e⟩)

theorem C.app {z : Nat} (h : C s r a b) (k : C s r c z) :
    C s r (table s a c) (table s b z) := by
  let u := min s r
  have hu : u ≤ s := Nat.min_le_left ..
  have eq := congr (congrArg (table u) (show a % 2^u = b % 2^u from h))
    (show c % 2^u = z % 2^u from k)
  unfold C
  rw [project hu, project hu]
  simpa only [table_mod_left, table_mod_right] using eq

theorem C.read {x : Nat} (h : C s r a b) (g : act s a x < r) :
    act s a x = act s b x := by
  have same : Fib16.FiniteTable.congruent s r a b := by
    rwa [Fib16.FiniteTable.congruent, Nat.min_comm]
  rw [act_eq_canonical] at g
  rw [act_eq_canonical, act_eq_canonical]
  exact Fib16.FiniteTable.congruent_read Fib16.tables s same g

/-- Columns can be read modulo any zero of their row. -/
private theorem foldCol {i P m : Nat} (zero : table i P m = 0) (x : Nat) :
    table i P x = table i P (x % m) :=
  (reduce (Nat.mod_lt P (Nat.two_pow_pos i)) zero x).symm

theorem C.transport (h : C s r a b) (P : Nat) :
    C s (act s P r) (table s P a) (table s P b) := by
  let j := act s P r
  have hj : j ≤ s := act_le s P r
  have z : table j P (2^(min s r)) = 0 := by
    rw [zero_iff, ← v_table hj]
    show j ≤ act s P (min s r)
    rw [act_trim]
    exact Nat.le_refl j
  unfold C at h ⊢
  rw [Nat.min_eq_right hj, project hj, project hj, foldCol z a, foldCol z b, h]

theorem C.cancelOne (h : C s r (table s a 1) (table s b 1)) : C s r a b := by
  let m := 2^(min s r)
  have divides : m ∣ 2^s := Nat.pow_dvd_pow 2 (Nat.min_le_left ..)
  have eq : (a+1) % m = (b+1) % m := by
    unfold C at h
    rw [table_one, table_one, Nat.mod_mod_of_dvd _ divides, Nat.mod_mod_of_dvd _ divides] at h
    exact h
  have pos : 1 ≤ m := Nat.two_pow_pos _
  have back (x : Nat) : ((x+1)%m + (m-1)) % m = x % m := by
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_of_le pos, Nat.add_mod_right]
  exact (back a).symm.trans ((congrArg (fun x => (x + (m-1)) % m) eq).trans (back b))

theorem C.appRight (h : C s r a b) (T : Nat) : C s r (table s a T) (table s b T) :=
  h.app (C.refl s r T)

theorem C.compose (h : C s r a b) (W : Nat) :
    C s (act s W r) (comp s W a) (comp s W b) := by
  apply C.cancelOne
  simp only [comp_table]
  exact (h.appRight 1).transport W

theorem C.compRight (h : C s r a b) (E : Nat) : C s r (comp s a E) (comp s b E) := by
  apply C.cancelOne
  simp only [comp_table]
  exact h.appRight (table s E 1)

end Astra.Table
