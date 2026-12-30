import Fib16.Tables.Small
import Fib16.Tables.Congruence

/-!
# Initial readings in ordinary binary Laver tables

The low data and their names follow Beren's Rush16 audit with AstraMath.
We derive them by projection from order nine. The congruence method for
comparing row actions follows hzyhhzy's finite Laver table proofs.
-/

set_option autoImplicit false
open Laver
namespace Astra.Table

variable {s : Nat}

theorem inc (h : 9 ≤ s) (n : Nat) (hn : n ≤ 15) :
    table s n 1 = n+1 :=
  (table_one s n).trans (Nat.mod_eq_of_lt
    (Nat.lt_of_lt_of_le (by omega : n+1 < 2^9) (Nat.pow_le_pow_right (by decide) h)))

theorem next (h : 9 ≤ s) (n x : Nat) (hn : n ≤ 15) :
    act s (n+1) (act s n x) = act s n (act s 1 x) := by
  simpa only [inc h n hn] using act_intertwine s n 1 x

/-- Actions and valuations known below the projection bound. -/
structure Low (s : Nat) : Prop where
  j1_0 : act s 1 0 = 1
  j1_1 : act s 1 1 = 2
  j1_2 : act s 1 2 = 4
  j1_3 : act s 1 3 = 8
  j2_1 : act s 2 1 = 2
  j2_2 : act s 2 2 = 4
  j3_0 : act s 3 0 = 2
  j3_1 : act s 3 1 = 3
  j3_2 : act s 3 2 = 4
  j3_3 : act s 3 3 = 5
  j4_2 : act s 4 2 = 3
  j5_1 : act s 5 1 = 3
  j6_1 : act s 6 1 = 3
  j7_0 : act s 7 0 = 3
  j7_1 : act s 7 1 = 4
  j8_2 : act s 8 2 = 2
  j8_3 : act s 8 3 = 4
  j9_1 : act s 9 1 = 2
  j10_1 : act s 10 1 = 2
  j11_0 : act s 11 0 = 2
  j11_1 : act s 11 1 = 4
  j12_2 : act s 12 2 = 4
  j13_0 : act s 13 0 = 1
  j13_1 : act s 13 1 = 4
  v1 : v s 1 = 0
  v2 : v s 2 = 1
  v3 : v s 3 = 0
  v4 : v s 4 = 2
  v8 : v s 8 = 3
  lo : 9 ≤ act s 7 2
  sq : C s 3 (comp s 1 1) 3

private theorem lookupClip (h : 9 ≤ s) {a : Nat} (ha : a < 512) (t : Nat) :
    min 9 (act s a t) = v 9 (Small.lookup a (2^t)) := by
  rw [← act_clip h, act, Small.exactLookup _ _ ha]

private theorem exactAction (h : 9 ≤ s) {a t r : Nat}
    (ha : a < 512) (hr : r < 9) (eq : v 9 (Small.lookup a (2^t)) = r) :
    act s a t = r := by
  have same := (lookupClip h ha t).trans eq
  omega

private theorem exactValuation (h : 9 ≤ s) {a r : Nat}
    (hr : r < 9) (eq : v 9 a = r) : v s a = r := by
  have same := (v_clip h a).symm.trans eq
  omega

private theorem lowerSeven (h : 9 ≤ s) : 9 ≤ act s 7 2 := by
  have eq : v 9 (Small.lookup 7 4) = 9 := by decide +kernel
  exact Nat.le_trans (Nat.le_of_eq (eq.symm.trans
    (lookupClip h (by decide : 7 < 512) 2).symm)) (Nat.min_le_right ..)

/-- The order-nine entry 1 * 2 is 12, so the row for composition
has index 11 modulo 512 and therefore index 3 modulo 8. -/
private theorem square (h : 9 ≤ s) : C s 3 (comp s 1 1) 3 := by
  have dvd := Nat.pow_dvd_pow 2 h
  have wrap : (2^s - 1) % 512 = 511 := by
    have z : 2^s % 512 = 0 := Nat.mod_eq_zero_of_dvd dvd
    have pos := Nat.two_pow_pos s
    omega
  have first : table s 1 2 % 512 = 12 := by
    rw [show 512 = 2^9 by decide, project h, Small.exactLookup _ _ (by decide)]
    decide +kernel
  have e : C s 9 (comp s 1 1) 11 := by
    unfold C comp
    rw [Nat.min_eq_right h, Nat.mod_mod_of_dvd _ dvd, Nat.add_mod]
    change (table s 1 2 % 512 + (2^s - 1) % 512) % 512 = 11 % 512
    rw [first, wrap]
  have z : C s 3 11 3 := by
    unfold C
    rw [Nat.min_eq_right (by omega : 3 ≤ s)]
  exact Eq.trans (e.lower (by decide : 3 ≤ 9)) z

theorem low (h : 9 ≤ s) : Low s := by
  constructor
  all_goals
    first
    | apply exactAction h <;> decide +kernel
    | apply exactValuation h <;> decide +kernel
    | exact lowerSeven h
    | exact square h

end Astra.Table

namespace Astra
open Astra.Table

variable {s : Nat}

/-- If row i carries x to p and j(x) to q, the next row carries p to q. -/
private theorem carry (h : 9 ≤ s) {i x p y q : Nat}
    (a : act s i x = p) (b : act s 1 x = y)
    (c : act s i y = q) (hi : i ≤ 15) : act s (i+1) p = q := by
  rw [← a, next h i x hi, b, c]

theorem links (h : 9 ≤ s) :
    act s 5 3 = act s 1 4 ∧ act s 6 3 = act s 5 2 ∧ act s 7 3 = act s 6 2 := by
  have l := low h
  have r2 := carry h l.j1_2 l.j1_2 rfl (by decide)
  have r3 := carry h l.j2_2 l.j1_2 r2 (by decide)
  have r4 := carry h l.j3_2 l.j1_2 r3 (by decide)
  exact ⟨carry h l.j4_2 l.j1_2 r4 (by decide),
         carry h l.j5_1 l.j1_1 rfl (by decide),
         carry h l.j6_1 l.j1_1 rfl (by decide)⟩

/-- Transport the square congruence by row six and read directly at one,
since applying row seven to one gives four. -/
theorem atSeven (h : 9 ≤ s) : act s 7 4 ≤ act s 5 2 := by
  rw [← (links h).2.1]
  rcases Nat.lt_or_ge (act s 6 3) s with live | full
  · have l := low h
    have e := appRead s 6 3 1 l.j6_1 l.j3_1
    have b := strictAt (table s 6 3) (by decide : 1 < 3) (e.symm ▸ live)
    have lt : act s (table s 6 3) 1 < act s 6 3 := by rwa [e] at b
    have t := (l.sq.transport 6).symm
    rw [app_comp, inc h 6 (by decide)] at t
    have read := t.read lt
    rw [act_comp, l.j7_1] at read
    exact Nat.le_of_lt (read ▸ lt)
  · exact Nat.le_trans (act_le ..) full

theorem lowChain (h9 : 9 ≤ s) :
    act s 11 2 = act s 7 2 ∧ act s 13 4 = act s 7 2 := by
  have l := low h9
  have r8 := carry h9 l.j7_1 l.j1_1 rfl (by decide)
  have r9 := carry h9 l.j8_2 l.j1_2 r8 (by decide)
  have r10 := carry h9 l.j9_1 l.j1_1 r9 (by decide)
  have r11 := carry h9 l.j10_1 l.j1_1 r10 (by decide)
  have r12 := carry h9 l.j11_1 l.j1_1 r11 (by decide)
  exact ⟨r11, carry h9 l.j12_2 l.j1_2 r12 (by decide)⟩

end Astra
