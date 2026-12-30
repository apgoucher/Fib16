import Fib16.Tables.Delta
import Fib16.Tables.Restart
import Fib16.Tables.Representatives
import Fib16.Rows

/-! Finite action comparisons for the fixed part of the Fibonacci word. -/
set_option autoImplicit false
namespace Fib16.Grid
open Laver Astra Astra.Table Astra.Sharp
variable {s : Nat}

theorem j13_2 (h : 17 ≤ s) : act s 13 2 = 16 := by
  have h9 : 9 ≤ s := by omega
  have e := Astra.Table.next h9 13 1 (by decide)
  rw [(low h9).j13_1,(low h9).j1_1,Astra.delta h] at e
  exact e.symm

theorem j14_2 (h : 17 ≤ s) : act s 14 2 = 8 := by
  have a := act_clip (by omega : 9 ≤ s) 14 2
  rw [act,Small.exactLookup _ _ (by decide),
      show v 9 (Small.lookup 14 (2^2)) = 8 by decide +kernel] at a
  omega

theorem j9_0 (h : 17 ≤ s) : act s 9 0 = 1 := by
  have a := act_clip (by omega : 9 ≤ s) 9 0
  rw [act,Small.exactLookup _ _ (by decide),
      show v 9 (Small.lookup 9 (2^0)) = 1 by decide +kernel] at a
  omega

theorem j8_4 (h : 17 ≤ s) : act s 8 4 = act s 7 2 := by
  have h9 : 9 ≤ s := by omega
  simpa only [(low h9).j7_1,(low h9).j1_1] using Astra.Table.next h9 7 1 (by decide)

theorem j9_2 (h : 17 ≤ s) : act s 9 2 = act s 7 2 := by
  have h9 : 9 ≤ s := by omega
  simpa only [(low h9).j8_2,(low h9).j1_2,j8_4 h] using Astra.Table.next h9 8 2 (by decide)

theorem j10_2 (h : 17 ≤ s) : act s 10 2 = act s 7 2 := by
  have h9 : 9 ≤ s := by omega
  simpa only [(low h9).j9_1,(low h9).j1_1,j9_2 h] using Astra.Table.next h9 9 1 (by decide)

theorem j14_16 (h : 17 ≤ s) : act s 14 16 = act s 7 2 := by
  have h9 : 9 ≤ s := by omega
  simpa only [j13_2 h,(low h9).j1_2,(Astra.lowChain h9).2] using
    Astra.Table.next h9 13 2 (by decide)

theorem mu17 (h : 17 ≤ s) : 17 ≤ act s 7 2 := by
  have a := (Astra.lowChain (by omega : 9 ≤ s)).2
  have b := act_strict (a:=13) (u:=2) (by rw [j13_2 h]; omega) (by decide : 2 < 4)
  rw [j13_2 h,a] at b
  exact b

theorem sevenMuStrict (h : 17 ≤ s) (top : act s 5 2 < s) :
    act s 7 (act s 7 2) < act s 5 2 := by
  have h9 : 9 ≤ s := by omega
  have l := low h9
  rw [← (Astra.links h9).2.1] at top ⊢
  have sq := l.sq.transport 6
  rw [app_comp, inc h9 6 (by decide)] at sq
  have z := appRead s 6 3 1 l.j6_1 l.j3_1
  have k := strictAt _ (by decide : 2 < 3) (Nat.lt_of_le_of_lt (Nat.le_of_eq z) top)
  rw [z] at k
  have r := sq.symm.read k
  rw [act_comp] at r
  exact r ▸ k

theorem sevenMu (h : 17 ≤ s) : act s 7 (act s 7 2) ≤ act s 5 2 := by
  by_cases top : act s 5 2 < s
  · exact Nat.le_of_lt (sevenMuStrict h top)
  exact Nat.le_trans (act_le ..) (by omega)

theorem muK (h : 17 ≤ s) : act s 7 2 ≤ act s 1 4 := by
  have h9 : 9 ≤ s := by omega
  have a := act_ge (act_le s 7 2) 7
  have b := sevenMu h
  have c := act_mono (s:=s) (a:=5) (by decide : 2 ≤ 3)
  rw [(Astra.links h9).1] at c
  omega

/-! Small values lift from order nine by projection. -/

private theorem readSmall (h : 17 ≤ s) (a y t i : Nat)
    (e : a % 2^9 = t) (ht : t < 512) (hy : y < 9)
    (val : v 9 (Small.lookup t (2^i)) = y) : act s a i = y := by
  have c := act_clip (by omega : 9 ≤ s) a i
  conv at c =>
    lhs
    unfold act
    rw [← table_mod_left, e, Small.exactLookup _ _ ht]
  omega

private theorem smallEntry (h : 17 ≤ s) (a t b d : Nat)
    (e : a % 2^9 = t) (ht : t < 512)
    (val : Small.lookup t b = d) : table s a b % 2^9 = d := by
  rw [project (by omega : 9 ≤ s), ← table_mod_left, e, Small.exactLookup _ _ ht, val]

private theorem z9 (h : 17 ≤ s) : Z s % 2^9 = 271 :=
  smallEntry h 14 14 5 271 rfl (by decide) (by decide +kernel)

theorem z0 (h : 17 ≤ s) : act s (Z s) 0 = 4 :=
  readSmall h _ 4 271 0 (z9 h) (by decide) (by decide) (by decide +kernel)

theorem z1 (h : 17 ≤ s) : act s (Z s) 1 = 5 :=
  readSmall h _ 5 271 1 (z9 h) (by decide) (by decide) (by decide +kernel)

theorem z2 (h : 17 ≤ s) : act s (Z s) 2 = 6 :=
  readSmall h _ 6 271 2 (z9 h) (by decide) (by decide) (by decide +kernel)

private theorem u9 (h : 17 ≤ s) : U s % 2^9 = 400 :=
  smallEntry h (Z s) 271 9 400 (z9 h) (by decide) (by decide +kernel)

theorem u2 (h : 17 ≤ s) : act s (U s) 2 = 2 :=
  readSmall h _ 2 400 2 (u9 h) (by decide) (by decide) (by decide +kernel)

theorem u4 (h : 17 ≤ s) : act s (U s) 4 = 5 :=
  readSmall h _ 5 400 4 (u9 h) (by decide) (by decide) (by decide +kernel)

theorem u5 (h : 17 ≤ s) : act s (U s) 5 = 6 :=
  readSmall h _ 6 400 5 (u9 h) (by decide) (by decide) (by decide +kernel)

private theorem x29 (h : 17 ≤ s) : X2 s % 2^9 = 409 :=
  smallEntry h (U s) 400 9 409 (u9 h) (by decide) (by decide +kernel)

theorem x2_1 (h : 17 ≤ s) : act s (X2 s) 1 = 2 :=
  readSmall h _ 2 409 1 (x29 h) (by decide) (by decide) (by decide +kernel)

private theorem x39 (h : 17 ≤ s) : X3 s % 2^9 = 410 :=
  smallEntry h (X2 s) 409 9 410 (x29 h) (by decide) (by decide +kernel)

theorem x3_1 (h : 17 ≤ s) : act s (X3 s) 1 = 2 :=
  readSmall h _ 2 410 1 (x39 h) (by decide) (by decide) (by decide +kernel)

private theorem x49 (h : 17 ≤ s) : X4 s % 2^9 = 411 :=
  smallEntry h (X3 s) 410 9 411 (x39 h) (by decide) (by decide +kernel)

theorem x4_1 (h : 17 ≤ s) : act s (X4 s) 1 = 5 :=
  readSmall h _ 5 411 1 (x49 h) (by decide) (by decide) (by decide +kernel)

private theorem v9 (h : 17 ≤ s) : V s % 2^9 = 412 :=
  smallEntry h (X4 s) 411 9 412 (x49 h) (by decide) (by decide +kernel)

theorem v2 (h : 17 ≤ s) : act s (V s) 2 = 5 :=
  readSmall h _ 5 412 2 (v9 h) (by decide) (by decide) (by decide +kernel)

private theorem q9 (h : 17 ≤ s) : Q s % 2^9 = 477 :=
  smallEntry h (V s) 412 9 477 (v9 h) (by decide) (by decide +kernel)

theorem q1 (h : 17 ≤ s) : act s (Q s) 1 = 5 :=
  readSmall h _ 5 477 1 (q9 h) (by decide) (by decide) (by decide +kernel)

theorem vG (h : 17 ≤ s) : v s (G s) = 5 := by
  have b : v s 6 = 1 := by
    have e := v_clip (by omega : 9 ≤ s) 6
    rw [show v 9 6 = 1 by decide] at e
    omega
  rw [G,act_spec,b,q1 h]

/-! Representative comparisons through rows 9 to 13. -/

private theorem from12 (h : 17 ≤ s) {E k : Nat} (hk : k < s)
    (p : Rep s (comp s E 12) 4 k) : act s E 16 < k := by
  have h9 : 9 ≤ s := by omega
  have l := low h9
  have t := rep_step (E:=E) (W:=12) (T:=1) (z:=2) hk p (by decide) (Nat.le_of_eq l.j1_2)
  rw [inc h9 12 (by decide),l.j12_2] at t
  obtain ⟨D,d,r⟩ := t
  have b := Nat.lt_of_lt_of_le (strictAt D (by decide : 2 < 4) (by omega)) r
  have eq := d.read b
  rw [act_comp,j13_2 h] at eq
  rwa [← eq]

private theorem from11 (h : 17 ≤ s) {E k : Nat} (hk : k < s)
    (p : Rep s (comp s E 11) 2 k) : act s E 16 < k := by
  have h9 : 9 ≤ s := by omega
  have l := low h9
  have t := rep_step (E:=E) (W:=11) (T:=1) (z:=1) hk p (by decide) (Nat.le_of_eq l.j1_1)
  rw [inc h9 11 (by decide),l.j11_1] at t
  exact from12 h hk t

private theorem from9 (h : 17 ≤ s) {E k : Nat} (hk : k < s)
    (p : Rep s (comp s E 9) 2 k) : act s E 16 < k := by
  have h9 : 9 ≤ s := by omega
  have l := low h9
  have t := rep_step (E:=E) (W:=9) (T:=1) (z:=1) hk p (by decide) (Nat.le_of_eq l.j1_1)
  rw [inc h9 9 (by decide),l.j9_1] at t
  have u := rep_step (E:=E) (W:=10) (T:=1) (z:=1) hk t (by decide) (Nat.le_of_eq l.j1_1)
  rw [inc h9 10 (by decide),l.j10_1] at u
  exact from11 h hk u

private theorem congrU (h : 17 ≤ s) : C s 4 (U s) 0 := by
  have hu := u9 h
  unfold C
  rw [Nat.min_eq_right (by omega : 4 ≤ s)]
  omega

private theorem congrV (h : 17 ≤ s) : C s 2 (V s) 0 := by
  have hv := v9 h
  unfold C
  rw [Nat.min_eq_right (by omega : 2 ≤ s)]
  omega

theorem q2High (h : 17 ≤ s) (hk : act s (Q s) 2 < s) :
    act s (V s) 16 < act s (Q s) 2 := by
  have c := (congrV h).compose (Q s)
  rw [(comp_zero ..).1,Nat.mod_eq_of_lt (show Q s < 2^s from table_lt ..)] at c
  unfold Q at c
  rw [comp_intertwine] at c
  exact from9 h hk ⟨Q s,c.symm,Nat.le_refl _⟩

theorem x2_2 (h : 17 ≤ s) : act s (X2 s) 2 = act s (U s) (act s 7 2) :=
  appRead s _ _ _ (u2 h) (j9_2 h)

theorem x3_2 (h : 17 ≤ s) : act s (X3 s) 2 = act s (X2 s) 2 :=
  appRead s _ _ _ (x2_1 h) (low (by omega : 9 ≤ s)).j9_1

theorem x4_2 (h : 17 ≤ s) : act s (X4 s) 2 = act s (X3 s) 2 :=
  appRead s _ _ _ (x3_1 h) (low (by omega : 9 ≤ s)).j9_1

theorem v5 (h : 17 ≤ s) : act s (V s) 5 = act s (X4 s) 2 :=
  appRead s _ _ _ (x4_1 h) (low (by omega : 9 ≤ s)).j9_1

private theorem initialNine (h : 17 ≤ s) : C s 3 9 (table s (U s) 1) := by
  have e : C s 3 (table s (U s) 1) (table s 0 1) :=
    ((congrU h).lower (by decide : 3 ≤ 4)).appRight 1
  rw [inc (by omega : 9 ≤ s) 0 (by decide)] at e
  have d : C s 3 9 (0+1) := by rw [C,Nat.min_eq_right (by omega : 3 ≤ s)]
  exact Eq.trans d e.symm

theorem cut12 (h : 17 ≤ s) :
    C s (act s (U s) 6) (V s) (table s (U s) 12) := by
  have h9 : 9 ≤ s := by omega
  have m := mu17 h
  have g := initialNine h
  have c3 := (g.transport (X2 s)).lower
    (show act s (U s) 6 ≤ act s (X2 s) 3 by
      apply Nat.le_trans _ (act_mono (by decide : 2 ≤ 3))
      rw [x2_2 h]
      exact act_mono (by omega))
  have c4 := (g.transport (X3 s)).lower
    (show act s (U s) 6 ≤ act s (X3 s) 3 by
      apply Nat.le_trans _ (act_mono (by decide : 2 ≤ 3))
      rw [x3_2 h,x2_2 h]
      exact act_mono (by omega))
  have c5 := (g.transport (X4 s)).lower
    (show act s (U s) 6 ≤ act s (X4 s) 3 by
      apply Nat.le_trans _ (act_mono (by decide : 2 ≤ 3))
      rw [x4_2 h,x3_2 h,x2_2 h]
      exact act_mono (by omega))
  change C s _ (X3 s) (table s (table s (U s) 9) _) at c3
  rw [← ld,inc h9 9 (by decide)] at c3
  have c4' := Eq.trans c4 (c3.appRight (table s (U s) 1))
  change C s (act s (U s) 6) (X4 s) (table s (table s (U s) 10) (table s (U s) 1)) at c4'
  rw [← ld,inc h9 10 (by decide)] at c4'
  have c5' := Eq.trans c5 (c4'.appRight (table s (U s) 1))
  change C s (act s (U s) 6) (V s) (table s (table s (U s) 11) (table s (U s) 1)) at c5'
  rw [← ld,inc h9 11 (by decide)] at c5'
  exact c5'

theorem v4High (h : 17 ≤ s) (hk : act s (V s) 4 < s) :
    act s (U s) 6 < act s (V s) 4 := by
  apply Nat.lt_of_not_ge
  intro small
  have c := (congrU h).compose (V s)
  rw [(comp_zero ..).1,Nat.mod_eq_of_lt (show V s < 2^s from table_lt ..)] at c
  have d := ((cut12 h).lower small).compRight (U s)
  rw [comp_intertwine] at d
  have hi := from12 h (E:=U s) hk ⟨V s,Eq.trans c.symm d,Nat.le_refl _⟩
  have z := act_mono (s:=s) (a:=U s) (by decide : 6 ≤ 16)
  omega

theorem sixNines (h : 17 ≤ s) (hk : act s (Q s) 2 < s) :
    act s (U s) 6 < act s (V s) 4 ∧ act s (V s) 4 < act s (Q s) 2 := by
  have b := q2High h hk
  have c := act_mono (s:=s) (a:=V s) (by decide : 4 ≤ 16)
  exact ⟨v4High h (by omega),by omega⟩

theorem u6 (h : 17 ≤ s) :
    act s (U s) 6 = act s 14 (act s 5 16) := by
  rw [show act s (U s) 6 = act s (Z s) (act s 7 2) from
      appRead s _ _ _ (z2 h) (j9_2 h)]
  exact appRead s 14 5 16 (j14_16 h) rfl

theorem g5_eq (h : 17 ≤ s) : act s (G s) 5 = act s (Q s) 3 :=
  appRead s _ _ _ (q1 h) (low (by omega : 9 ≤ s)).j6_1

theorem g5 (h : 17 ≤ s) (hr : act s 14 (act s 1 4) < s) :
    act s 14 (act s 1 4) < act s (G s) 5 := by
  rw [g5_eq h]
  by_cases top : act s (Q s) 3 < s
  · have a := strictAt _ (by decide : 2 < 3) top
    obtain ⟨d,b⟩ := sixNines h (Nat.lt_trans a top)
    rw [u6 h] at d
    have e := act_mono (s:=s) (a:=14) (act_mono (s:=s) (a:=5) (by decide : 3 ≤ 16))
    rw [(Astra.links (by omega : 9 ≤ s)).1] at e
    omega
  omega

/-! The finite substitute for the estimate on the eighth input of row nine. -/

private theorem lowComp (h : 17 ≤ s) : C s 16 (comp s 1 3) (comp s 14 1) := by
  have h9 : 9 ≤ s := by omega
  have h16 : 16 ≤ s := by omega
  have m := mu17 h
  have h5 := Nat.le_trans (act_ge (act_le s 7 2) 7) (sevenMu h)
  have h6 : act s 7 2 ≤ act s 6 2 := by
    rw [← (Astra.links h9).2.2]
    exact act_mono (by decide)
  have hl : 16 ≤ act s 7 2 := by omega
  have c : C s 16 (table s 1 2) 12 := by
    have t := twelve h16 (by decide) (by omega) (by omega) hl
      (by apply Nat.le_trans _ (act_mono (by decide : 2 ≤ 3)); rw [j9_2 h]; exact hl)
      (by apply Nat.le_trans _ (act_mono (by decide : 2 ≤ 3)); rw [j10_2 h]; exact hl)
      (by apply Nat.le_trans _ (act_mono (by decide : 2 ≤ 3))
          rw [(Astra.lowChain h9).1]
          exact hl)
    rw [C,Nat.min_eq_right h16,project h16,t]
  have d : C s 16 (table s 13 13) 14 := by
    have p : rowPeriod 16 13 ∣ 2^2 := (v_table h16 _ _).mp (Nat.le_of_eq (j13_2 h).symm)
    have sh := (shift_iff 16 13 12).mpr (Nat.dvd_trans p (by decide)) 1 (by decide)
    rw [C,Nat.min_eq_right h16,project h16]
    exact sh.trans (table_one 16 13)
  have e : C s 16 (table s 1 3) 14 := by
    rw [show 3 = 2+1 from rfl, table_step s 1 2]
    have a := c.appRight 2
    rw [show 2 = 1+1 from rfl,table_step s 12 1,inc h9 12 (by decide)] at a
    exact Eq.trans a d
  apply C.cancelOne
  rw [comp_table,comp_table,inc h9 3 (by decide),inc h9 1 (by decide),table_step s 1 3]
  exact e.appRight 2

private theorem eightThree (h : 17 ≤ s) :
    C s (act s 7 2) (table s 8 3) 11 := by
  have h9 : 9 ≤ s := by omega
  have c : C s 3 9 1 := by rw [C,Nat.min_eq_right (by omega : 3 ≤ s)]
  have a := (c.transport 9).lower
    (show act s 7 2 ≤ act s 9 3 by rw [← j9_2 h]; exact act_mono (by decide))
  have b := (c.transport 10).lower
    (show act s 7 2 ≤ act s 10 3 by rw [← j10_2 h]; exact act_mono (by decide))
  rw [inc h9 9 (by decide)] at a
  rw [inc h9 10 (by decide)] at b
  rw [show 3 = 2+1 from rfl,table_step s 8 2,show 2 = 1+1 from rfl,
    table_step s 8 1,inc h9 8 (by decide)]
  exact Eq.trans (a.appRight 9) b

theorem nineBound (h : 17 ≤ s) (hk : act s 8 16 < s) :
    act s 9 16 < act s 8 16 := by
  have h9 : 9 ≤ s := by omega
  have h16 : 16 ≤ act s 1 4 := Nat.le_trans
    (Nat.le_trans (by decide : 16 ≤ 17) (mu17 h)) (muK h)
  have k9 : act s 8 16 ≤ act s 9 (act s 7 2) := by
    have e := Astra.Table.next h9 8 4 (by decide)
    rw [j8_4 h] at e
    exact Nat.le_trans (act_mono h16) (Nat.le_of_eq e.symm)
  have a := (lowComp h).symm.compose 8
  have w : act s (comp s 8 (comp s 14 1)) 2 = act s 8 16 := by
    rw [act_comp,act_comp,(low h9).j1_2,Astra.delta h]
  have b := (((eightThree h).compose 9).lower k9).compRight 8
  rw [← comp_assoc s 8 1 3, ← comp_intertwine s 8 1,inc h9 8 (by decide),
      comp_assoc s 9 8 3, ← comp_intertwine s 8 3,
      ← comp_assoc s 9 (table s 8 3) 8] at a
  have rep : Rep s (comp s (comp s 9 11) 8) 2 (act s 8 16) :=
    ⟨_,Eq.trans a b,Nat.le_of_eq w⟩
  apply from11 h hk
  by_cases small : act s (comp s 9 11) 2 ≤ act s 8 16
  · exact ⟨_,C.refl ..,small⟩
  have z : C s 2 8 0 := by rw [C,Nat.min_eq_right (by omega : 2 ≤ s)]
  have t := (z.compose (comp s 9 11)).lower (Nat.le_of_not_ge small)
  rw [(comp_zero ..).1,Nat.mod_eq_of_lt (comp_lt ..)] at t
  obtain ⟨D,d,r⟩ := rep
  exact ⟨D,Eq.trans d t,r⟩

theorem NineSixteen (h : 17 ≤ s) : act s 9 16 ≤ act s 1 4 := by
  have a : act s 9 16 ≤ act s 8 16 := by
    by_cases top : act s 8 16 < s
    · exact Nat.le_of_lt (nineBound h top)
    exact Nat.le_trans (act_le ..) (by omega)
  have h9 : 9 ≤ s := by omega
  have e := Astra.Table.next h9 7 2 (by decide)
  rw [(low h9).j1_2] at e
  have m := mu17 h
  have b := act_mono (s:=s) (a:=8) (by omega : 16 ≤ act s 7 2)
  have c := act_mono (s:=s) (a:=7) (by omega : 4 ≤ act s 7 2)
  have d := sevenMu h
  have f := act_mono (s:=s) (a:=5) (by decide : 2 ≤ 3)
  rw [(Astra.links h9).1] at f
  change act s 8 _ = _ at e
  omega

end Fib16.Grid
