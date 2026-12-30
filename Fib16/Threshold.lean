import Fib16.Tables.Threshold

/-!
# Reading three successive thresholds in one finite table

The assumptions provide the three hits starting at 17. The first order
for the third hit is large enough to read all three thresholds starting
at 16 as well.
-/

set_option autoImplicit false
namespace Fib16
open Laver Astra

private theorem hitIndex {k s : Nat} (h : Hit k s) : k ≤ s := by
  obtain ⟨r, rs, e⟩ := rowPeriod_power s 1
  have p : 2^k ≤ rowPeriod s 1 := h.2
  rw [e, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at p
  exact Nat.le_trans p rs

private theorem earlierHit {k t s : Nat} (a : Hit k t) (b : Hit t s) : Hit k s :=
  ⟨b.1, Nat.le_trans (Nat.pow_le_pow_right (by decide) (hitIndex a)) b.2⟩

private theorem readThreshold {s k n : Nat} (hit : Hit n s) (index : n = k+1)
    (p : Reaches n) : q n p = act s 1 k + 1 := by
  subst n
  exact q_visible hit p

private theorem makeThreshold {s k n : Nat} (index : n = k+1) (vis : act s 1 k < s) :
    ∃ d : Reaches n, q n d = act s 1 k + 1 := by
  subst n
  have hit := (hit_succ_iff k s).mpr vis
  exact ⟨⟨s, hit⟩, q_visible hit _⟩

theorem thresholds (p1 : Reaches 17) (p2 : Reaches (q _ p1)) (p3 : Reaches (q _ p2)) :
    ∃ (d1 : Reaches 16) (d2 : Reaches (q _ d1)) (d3 : Reaches (q _ d2)),
      let s := q _ p3
      17 ≤ s ∧ act s 1 (act s 1 (act s 1 16)) < s ∧
      q _ d3 = act s 1 (act s 1 (act s 1 15)) + 1 := by
  let s := q _ p3
  have hit3 : Hit (q _ p2) s := (q_spec p3).1
  have hit2 := earlierHit (q_spec p2).1 hit3
  have hit1 := earlierHit (q_spec p1).1 hit2
  have bound := hitIndex hit1
  have e1 := q_visible (k:=16) hit1 p1
  have e2 := readThreshold hit2 e1 p2
  have e3 : s = act s 1 (act s 1 (act s 1 16)) + 1 := readThreshold hit3 e2 p3
  have live : act s 1 (act s 1 (act s 1 16)) < s := by omega
  have v3 : act s 1 (act s 1 (act s 1 15)) < s :=
    Nat.lt_of_le_of_lt (act_mono (act_mono (act_mono (by decide)))) live
  have v2 : act s 1 (act s 1 15) < s :=
    Nat.lt_of_le_of_lt (act_ge (act_le ..) 1) v3
  have v1 : act s 1 15 < s :=
    Nat.lt_of_le_of_lt (act_ge (act_le ..) 1) v2
  obtain ⟨d1, a⟩ := makeThreshold (n:=16) rfl v1
  obtain ⟨d2, b⟩ := makeThreshold a v2
  obtain ⟨d3, c⟩ := makeThreshold b v3
  exact ⟨d1, d2, d3, bound, live, c⟩

end Fib16
