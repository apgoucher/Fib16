import Fib16.Tables.Growth
import Fib16.Tables.Readings

/-!
# Four self-powers between the second and fourth readings of row 7

Beren's AstraMath Rush proof uses self-powers preserved by actions that
fix 0 and 1. Here we split the interval at the *third* reading of row 7.
Each half contains two such powers by using row 12, which sends 2 to 4
and 4 to the second reading of row 7. No order-17 computation is needed.
-/

set_option autoImplicit false
namespace Astra
open Laver Astra.Table

/-- Apply the map x ↦ x^x exactly n times. -/
def powers (n x : Nat) : Nat :=
  Nat.repeat (fun m => m ^ m) n x

namespace Boost
variable {s : Nat}

private theorem oneMono {x y : Nat} (xy : x ≤ y) : x^x ≤ y^y := by
  rcases Nat.eq_or_lt_of_le xy with eq | lt
  · rw [eq]; exact Nat.le_refl _
  · have pos := Nat.lt_of_le_of_lt (Nat.zero_le x) lt
    exact Nat.le_trans (Nat.pow_le_pow_left xy x) (Nat.pow_le_pow_right pos xy)

theorem mono {x y : Nat} (h : x ≤ y) (n : Nat) : powers n x ≤ powers n y := by
  induction n with
  | zero => exact h
  | succ _ ih => exact oneMono ih

/-- The lower bound remains true after applying any given action fixing 0 and 1,
provided the upper endpoint remains visible. -/
def Jump (s n a b : Nat) : Prop :=
  ∀ w, Fix s w 2 → act s w b < s → powers n (act s w a) ≤ act s w b

theorem fixed {a b : Nat} (h : 2 ≤ act s a (v s b)) : Fix s (table s a b) 2 := by
  rw [← act_spec] at h
  exact fun i hi => act_fix_below _ _ _ (Nat.lt_of_lt_of_le hi h)

private theorem composeFix {a b : Nat} (ha : Fix s a 2) (hb : Fix s b 2) :
    Fix s (comp s a b) 2 := by
  intro i hi
  exact (act_comp s a b i).trans (by rw [hb i hi, ha i hi])

/-- For any action F fixing 0 and 1, the row F * 1 sends
0 → 1 → F(2) → F(4). This gives one self-power. -/
private theorem throughFour (h : 9 ≤ s) {F : Nat} (hf : Fix s F 2)
    (bound : act s F 4 < s) : powers 1 (act s F 2) ≤ act s F 4 := by
  have z := appRead s F 1 0 (hf 0 (by decide)) (low h).j1_0
  have o := appRead s F 1 1 (hf 1 (by decide)) (low h).j1_1
  have t := appRead s F 1 2 rfl (low h).j1_2
  rw [hf 1 (by decide)] at z
  exact Nat.le_trans (self_power z o (t ▸ bound : act s (table s F 1) (act s F 2) < s))
    (Nat.le_of_eq t)

private theorem twelveFour (h : 9 ≤ s) : act s 12 4 = act s 7 2 := by
  have l := low h
  have e := next h 11 1 (by decide)
  rw [l.j11_1, l.j1_1] at e
  exact e.trans (lowChain h).1

/-- Apply the previous estimate to F and to F composed with row 12.
The common endpoint is F(4). -/
private theorem twice (h : 9 ≤ s) {F a : Nat} (hf : Fix s F 2)
    (ha : act s 7 2 ≤ a) (bound : act s F a < s) :
    powers 2 (act s F 2) ≤ act s F a := by
  have f12 : Fix s 12 2 :=
    (fix_iff (by omega : 2 ≤ s) 12).mpr ((le_v (by omega : 2 ≤ s) 12).mpr (by decide))
  have g : act s (comp s F 12) 4 ≤ act s F a := by
    rw [act_comp, twelveFour h]
    exact act_mono ha
  have u := throughFour h (composeFix hf f12) (Nat.lt_of_le_of_lt g bound)
  rw [act_comp, (low h).j12_2] at u
  have w : 4 ≤ a := Nat.le_trans (by decide : 4 ≤ 9) (Nat.le_trans (low h).lo ha)
  have t := throughFour h hf (Nat.lt_of_le_of_lt (act_mono w) bound)
  exact Nat.le_trans (oneMono t) (Nat.le_trans u g)

/-- For a row E sending 0,1 to i,k, factor the two readings of 7
through a row D fixing 0 and 1. Namely H = 7 * E fixes 0,1,2,
Z = H * 3 sends 0,1,2 to 2,a,b, and D = Z * 1 sends 2,a to a,b. -/
private theorem adjacentPair (h : 9 ≤ s) {E i k : Nat} (lo : 2 ≤ i)
    (ei : act s E 0 = i) (ek : act s E 1 = k) :
    Jump s 2 (act s 7 i) (act s 7 k) := by
  have l := low h
  let H := table s 7 E
  let Z := table s H 3
  let D := table s Z 1
  have lowH : Fix s H 3 := by
    have m : 3 ≤ v s H := by
      change 3 ≤ v s (table s 7 E)
      rw [act_spec, ← l.j7_0]
      exact act_mono (Nat.zero_le _)
    exact fun x hx => act_fix_below _ _ _ (Nat.lt_of_lt_of_le hx m)
  have z0 : act s Z 0 = 2 :=
    (appRead s H 3 0 (lowH 0 (by decide)) l.j3_0).trans (lowH 2 (by decide))
  have z1 : act s Z 1 = act s 7 i :=
    (appRead s H 3 1 (lowH 1 (by decide)) l.j3_1).trans (appRead s 7 E 0 l.j7_0 ei)
  have z2 : act s Z 2 = act s 7 k :=
    (appRead s H 3 2 (lowH 2 (by decide)) l.j3_2).trans (appRead s 7 E 1 l.j7_1 ek)
  have d : Fix s D 2 := fixed (by rw [l.v1, z0]; decide)
  have d2 : act s D 2 = act s 7 i := (appRead s Z 1 0 z0 l.j1_0).trans z1
  have di : act s D (act s 7 i) = act s 7 k := (appRead s Z 1 1 z1 l.j1_1).trans z2
  intro w hw cap
  have t := twice h (composeFix hw d) (act_mono lo)
    (by rw [act_comp, di]; exact cap)
  rw [act_comp, d2, act_comp, di] at t
  exact t

theorem four (h : 17 ≤ s) : Jump s 4 (act s 7 2) (act s 7 4) := by
  have h9 : 9 ≤ s := by omega
  have l := low h9
  intro w hw cap
  have mid : act s w (act s 7 3) < s :=
    Nat.lt_of_le_of_lt (act_mono (act_mono (by decide : 3 ≤ 4))) cap
  have first := adjacentPair h9 (by decide) l.j3_0 l.j3_1 w hw mid
  have last := adjacentPair h9 (by decide) l.j7_0 l.j7_1 w hw cap
  exact Nat.le_trans (mono first 2) last

end Boost
end Astra
