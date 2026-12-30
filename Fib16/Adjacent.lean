import Fib16.Fifteen
import Fib16.Descent

/-! Lower adjacent-input comparison from Appendix D of Paper/Fib16.tex.
The comparison is conditional only on visibility of the triple iterate at 16. -/

set_option autoImplicit false

namespace Fib16
open Laver Astra Astra.Table

namespace Adjacent

variable {s : Nat}

/-- Equality of row names, needed before applying both sides to row 3. -/
private theorem words (h : 9 ≤ s) :
    comp s (comp s 3 1) 1 = comp s 1 (comp s 3 2) := by
  have i : comp s 2 1 = comp s 1 1 := by
    have e := comp_intertwine s 1 1
    rwa [inc h 1 (by decide)] at e
  have ii : comp s 3 2 = comp s 2 1 := by
    have e := comp_intertwine s 2 1
    rwa [inc h 2 (by decide)] at e
  calc
    _ = comp s 3 (comp s 1 1) := comp_assoc ..
    _ = comp s 3 (comp s 2 1) := by rw [i]
    _ = comp s (comp s 3 2) 1 := (comp_assoc ..).symm
    _ = comp s (comp s 1 1) 1 := by rw [ii, i]
    _ = comp s 1 (comp s 1 1) := comp_assoc ..
    _ = comp s 1 (comp s 3 2) := by rw [ii, i]

private theorem rjj (h : 9 ≤ s) (x : Nat) :
    act s 3 (act s 1 (act s 1 x)) = act s 1 (act s 1 (act s 1 x)) := by
  have bj (i : Nat) : act s 2 (act s 1 i) = act s 1 (act s 1 i) :=
    next h 1 i (by decide)
  have r : act s 3 (act s 2 (act s 1 x)) = act s 2 (act s 1 (act s 1 x)) :=
    next h 2 _ (by decide)
  rwa [bj x, bj (act s 1 x)] at r

private theorem rj8 (h : 9 ≤ s) :
    act s 3 (act s 1 8) = act s 1 (act s 1 8) := by
  simpa only [(low h).j1_3] using rjj h 3

private theorem r6 (h : 9 ≤ s) : act s 3 6 = act s 1 8 := by
  have b3 : act s 2 3 = 6 := by
    have x := act_clip h 2 3
    rw [act, Small.exactLookup _ _ (by decide),
      show v 9 (Small.lookup 2 (2^3)) = 6 by decide +kernel] at x
    omega
  have b8 : act s 2 8 = act s 1 8 := by
    simpa only [(low h).j1_3] using next h 1 3 (by decide)
  simpa only [b3, (low h).j1_3, b8] using next h 2 3 (by decide)

private abbrev W (s : Nat) := comp s 3 1
private abbrev A (s : Nat) := table s 1 (table s 3 15)
private abbrev D (s : Nat) := table s (A s) (table s 3 2)

/-- The two low products agree after transport through different words.
Right multiplication by W*j carries this agreement from row 14 to row 15. -/
private theorem congruence (h : 9 ≤ s) (j3 : C s 16 (table s 1 3) 14)
    (b3 : C s 8 (table s 2 3) 15)
    (cap : act s 1 (act s 3 8) ≤ act s (W s) 16) :
    C s (act s 1 (act s 3 8)) (D s) (table s (W s) 15) := by
  have e : table s (W s) (table s 1 3) = table s 1 (table s 3 (table s 2 3)) := by
    simpa only [W, comp_table] using congrArg (fun a => table s a 3) (words h)
  have x := (j3.transport (W s)).lower cap
  rw [e] at x
  have y := (b3.transport 3).transport 1
  have c : C s (act s 1 (act s 3 8)) (A s) (table s (W s) 14) := Eq.trans y.symm x
  have u : table s (W s) 1 = table s 3 2 := by
    rw [W, comp_table, inc h 1 (by decide)]
  have z := c.appRight (table s (W s) 1)
  rw [← ld, inc h 14 (by decide), u] at z
  exact z

/-- D sends the test input W(8) exactly to the comparison cut. -/
private theorem reading (h : 9 ≤ s) :
    act s (D s) (act s (W s) 8) = act s 1 (act s 3 8) := by
  have f2 : act s 15 2 = 6 := by
    have x := act_clip h 15 2
    rw [act, Small.exactLookup _ _ (by decide),
      show v 9 (Small.lookup 15 (2^2)) = 6 by decide +kernel] at x
    omega
  have f4 : act s 15 4 = 8 := by
    have x := act_clip h 15 4
    rw [act, Small.exactLookup _ _ (by decide),
      show v 9 (Small.lookup 15 (2^4)) = 8 by decide +kernel] at x
    omega
  have l := low h
  have b4 : act s 2 4 = act s 1 4 := by
    simpa only [l.j1_2] using next h 1 2 (by decide)
  have r4 : act s 3 4 = act s 1 4 := by
    simpa only [l.j2_2, l.j1_2, b4] using next h 2 2 (by decide)
  have rk : act s 3 (act s 1 4) = act s 1 (act s 1 4) := by
    simpa only [l.j1_2] using rjj h 2
  have p : act s (table s 3 15) 4 = act s 1 8 :=
    (appRead s 3 15 2 l.j3_2 f2).trans (r6 h)
  have q := appRead s 3 15 4 r4 f4
  have ak : act s (A s) (act s 1 4) = act s (W s) 8 := by
    rw [A, act_intertwine, p, W, act_comp, rj8 h]
  have rb := (appRead s 3 2 4 r4 b4).trans rk
  rw [D, ← ak, act_intertwine, rb, A, act_intertwine, q]

/-- The lower comparison (5), established without assuming visibility of its RHS. -/
private theorem test (live : act s 1 (act s 1 (act s 1 16)) < s) :
    act s 3 (act s 1 15) < act s 1 (act s 3 8) := by
  have h17 : 17 ≤ s := visible_input (visible_input (visible_input live))
  have h : 9 ≤ s := by omega
  have liveW : act s (W s) 16 < s := by
    rw [W, act_comp]
    exact Nat.lt_of_le_of_lt (act_mono (act_ge (act_le s 1 16) 1))
      (by rwa [rjj h 16])
  rw [← act_comp]
  apply Nat.lt_of_not_ge
  intro bad
  have cap := Nat.le_trans bad (act_mono (by decide : 15 ≤ 16))
  have c := congruence h (jThree h17) (twoThree h17) cap
  exact Nat.not_le_of_lt (repFifteen liveW ⟨D s, c, Nat.le_of_eq (reading h)⟩) bad

local notation "f" => act s
local notation "j" => act s 1
local notation "b" => act s 3 8

private theorem u5 (h : 9 ≤ s) : f 4 5 = b := by
  simpa only [(low h).j3_3, (low h).j1_3] using next h 3 3 (by decide)

/-- Weak inequalities suffice here, even if an intermediate value saturates. -/
private theorem vb (h : 9 ≤ s) : f 5 b ≤ j b := by
  have jb : j 8 ≤ b := by
    rw [← r6 h]
    exact act_mono (by decide)
  calc
    _ = f 4 (j 5) := by simpa only [u5 h] using next h 4 5 (by decide)
    _ ≤ f 4 b := act_mono (Nat.le_trans (act_mono (by decide : 5 ≤ 8)) jb)
    _ = f 3 (j 8) := next h 3 8 (by decide)
    _ = j (j 8) := rj8 h
    _ ≤ j b := act_mono jb

private theorem vjb (live : j (j (j 16)) < s) : j (j (j 15)) < f 5 (j b) := by
  have h17 : 17 ≤ s := visible_input (visible_input (visible_input live))
  have h : 9 ≤ s := by omega
  have cut := test live
  by_cases cap : f 5 (j b) < s
  · have rise : f 3 (j 15) ≤ j (f 3 15) :=
      Nat.le_trans (Nat.le_of_lt cut) (act_mono (act_mono (by decide : 8 ≤ 15)))
    calc
      _ = f 3 (j (j 15)) := (rjj h 15).symm
      _ = f 4 (f 3 (j 15)) := (next h 3 (j 15) (by decide)).symm
      _ ≤ f 4 (j (f 3 15)) := act_mono rise
      _ = f 5 (f 4 (f 3 15)) := (next h 4 (f 3 15) (by decide)).symm
      _ = f 5 (f 3 (j 15)) := congrArg (f 5) (next h 3 15 (by decide))
      _ < f 5 (j b) := strictAt 5 cut cap
  · exact Nat.lt_of_le_of_lt (act_mono (act_mono (act_mono (by decide : 15 ≤ 16))))
      (Nat.lt_of_lt_of_le live (Nat.le_of_not_gt cap))

/-- After the strict step at row 5, only monotonicity and the successor
identity are needed to reach row 8. -/
private theorem reachEight (live : j (j (j 16)) < s)
    (mu : 17 ≤ f 7 2) (seven : f 7 (f 7 2) < j 4) (pay : f 6 (f 4 6) < j 16) :
    j (j (j 15)) < f 8 (j 4) := by
  have h17 : 17 ≤ s := visible_input (visible_input (visible_input live))
  have h : 9 ≤ s := by omega
  have pb : f 6 b ≤ j (f 7 2) := by
    rw [← u5 h]
    exact Nat.le_trans (act_mono (act_mono (by decide : 5 ≤ 6)))
      (Nat.le_trans (Nat.le_of_lt pay) (act_mono (by omega)))
  calc
    _ < f 5 (j b) := vjb live
    _ = f 6 (f 5 b) := (next h 5 b (by decide)).symm
    _ ≤ f 6 (j b) := act_mono (vb h)
    _ = f 7 (f 6 b) := (next h 6 b (by decide)).symm
    _ ≤ f 7 (j (f 7 2)) := act_mono pb
    _ = f 8 (f 7 (f 7 2)) := (next h 7 (f 7 2) (by decide)).symm
    _ ≤ f 8 (j 4) := act_mono (Nat.le_of_lt seven)

end Adjacent

/-- Lower half of the adjacent-input comparison. -/
theorem adjacent {s : Nat} (live : act s 1 (act s 1 (act s 1 16)) < s) :
    act s 1 (act s 1 (act s 1 15)) < act s 8 (act s 1 4) := by
  have d := descent (visible_input (visible_input live))
  apply Adjacent.reachEight live d.mu17 d.sevenK
  calc
    _ < act s 5 10 := d.pay6
    _ < act s 5 (act s 7 2) := d.pay10
    _ < act s 4 16 := d.descent5
    _ < act s 3 16 := d.descent4
    _ < act s 2 16 := d.descent3
    _ < act s 1 16 := d.descent2

end Fib16
