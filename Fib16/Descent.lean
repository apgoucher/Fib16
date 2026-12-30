import Fib16.Values

/-! The finite descent through row six. See the display labelled adj:descent
in Appendix D of Paper/Fib16.tex.
The three changes of representatives follow RowSixteen, Flip14 and
PurePivot of the three-huge-boundary library. All readings are in the
same ordinary finite table. -/
set_option autoImplicit false
namespace Fib16
open Laver Astra Astra.Table

structure Descent (s : Nat) : Prop where
  mu17 : 17 ≤ act s 7 2
  muTau : act s 7 2 < act s 6 2
  tauSigma : act s 6 2 < act s 5 2
  sigmaK : act s 5 2 < act s 1 4
  sevenSigma : act s 7 (act s 7 2) < act s 6 3
  sevenK : act s 7 (act s 7 2) < act s 1 4
  pay6 : act s 6 (act s 4 6) < act s 5 10
  pay10 : act s 5 10 < act s 5 (act s 7 2)
  descent5 : act s 5 (act s 7 2) < act s 4 16
  descent4 : act s 4 16 < act s 3 16
  descent3 : act s 3 16 < act s 2 16
  descent2 : act s 2 16 < act s 1 16
  K16 : act s 1 4 < act s 1 16

namespace Descent
variable {s : Nat}
local notation "f" => act s
local notation "j" => act s 1
local notation "K" => act s 1 4
local notation "μ" => act s 7 2
local infixl:70 " ⋆ " => table s
local notation "T" => table s 1 2
local notation "S" => table s 1 (table s 1 2)

private theorem lowT (h : 17 ≤ s) (hT : C s 17 T 12) :
    f (T ⋆ 1) 2 = 16 ∧ f T 2 = 4 ∧ v s T = 2 := by
  have hs : 9 ≤ s := by omega
  have l := low hs
  have c := hT.appRight 1
  rw [inc hs 12 (by decide)] at c
  have upper := value13two h
  have p := c.symm.read (x:=2) (by rw [upper]; decide)
  have a := hT.symm.read (x:=2) (by rw [l.j12_2]; decide)
  exact ⟨p.symm.trans upper, a.symm.trans l.j12_2,
    by rw [act_spec,l.v2,l.j1_1]⟩

private theorem shared (hs : 9 ≤ s) :
    S = 2 ⋆ T ∧ S = 3 ⋆ T ∧ 3 ⋆ 3 = T := by
  have h1 : 1 ⋆ 1 = 2 := inc hs 1 (by decide)
  have h2 : 2 ⋆ 1 = 3 := inc hs 2 (by decide)
  have tt := ld s 1 1 1
  rw [h1] at tt
  have ss := ld s 1 1 2
  rw [h1] at ss
  have b := ld s 2 1 2
  rw [h2,← tt] at b
  have a := ld s 2 1 1
  rw [h1,h2] at a
  exact ⟨ss,ss.trans b,a.symm.trans tt.symm⟩

/-- Replacing the inner 1 by C*1 is valid up to the old output. -/
private theorem down {c a : Nat} (hs : 9 ≤ s) (hc : v s c = 4)
    (above : 4 < f a 2) (live : f a 4 < s) :
    f (a ⋆ (c ⋆ 1)) 4 < f a 4 := by
  have l := low hs
  have g := act_intertwine s a 1 2
  rw [l.j1_2] at g
  have cap : f (a ⋆ 1) (f a 2) < s := by rw [g]; exact live
  have pr := strictAt _ above cap
  rw [g] at pr
  have h : C s 4 1 (c ⋆ 1) := by
    have z : c%2^4=0 := Nat.mod_eq_zero_of_dvd
      ((le_v (by omega : 4 ≤ s) c).mp (by omega))
    unfold C
    rw [Nat.min_eq_right (by omega : 4 ≤ s),project (by omega : 4 ≤ s),
      table_one,Nat.add_mod,z]
  rw [← (h.transport a).read pr]
  exact pr

private theorem firstTwo (h : 17 ≤ s) (hT : C s 17 T 12) (live : j 16 < s) :
    f 3 16 < f 2 16 ∧ f 2 16 < j 16 := by
  have hs : 9 ≤ s := by omega
  have l := low hs
  obtain ⟨x,t,z⟩ := lowT h hT
  have lift (i : Nat) (hi : i ≤ 15) (u : f i 2 = 4) (a : S = i ⋆ T) :
      f i 16 = f (S ⋆ (i+1)) 4 := by
    have g := act_intertwine s i (T ⋆ 1) 2
    rw [x,u,ld s i T 1,inc hs i hi,← a] at g
    exact g.symm
  have k : f S 4 = K := appRead s 1 T 2 l.j1_2 t
  have c : v s S = 4 := by rw [act_spec,z,l.j1_2]
  have fixed : f S 2 = 2 := act_fix_below s _ _ (by rw [c]; decide)
  have lk : 4 < K := by
    have u := act_strict (a:=1) (s:=s) (u:=2) (by rw [l.j1_2]; omega) (by decide : 2 < 4)
    rwa [l.j1_2] at u
  have step (i : Nat) (hi : i ≤ 15) (d : f i 2 = 4) (cap : f (S ⋆ i) 4 < s) :
      f (S ⋆ (i+1)) 4 < f (S ⋆ i) 4 := by
    have g := appRead s S i 2 fixed d
    have u := down hs c (a:=S ⋆ i) (by rw [g,k]; exact lk) cap
    rwa [← ld,inc hs i hi] at u
  have a := lift 1 (by decide) l.j1_2 rfl
  have b := lift 2 (by decide) l.j2_2 (shared hs).1
  have r := lift 3 (by decide) l.j3_2 (shared hs).2.1
  rw [a] at live
  rw [a,b,r]
  have d := step 2 (by decide) l.j2_2 live
  exact ⟨step 3 (by decide) l.j3_2 (Nat.lt_trans d live),d⟩

private theorem common (hs : 9 ≤ s) :
    f 3 4 = K ∧ f 4 4 = K ∧ f 5 3 = K := by
  have l := low hs
  have r := Astra.Table.next hs 1 2 (by decide)
  rw [l.j1_2] at r
  have t := Astra.Table.next hs 2 2 (by decide)
  rw [l.j2_2,l.j1_2,r] at t
  have u := Astra.Table.next hs 3 2 (by decide)
  rw [l.j3_2,l.j1_2,t] at u
  exact ⟨t,u,(Astra.links hs).1⟩

private theorem transport14 (hs : 9 ≤ s) (cong : C s 16 (1 ⋆ 3) 14) (i : Nat)
    (hi : i ≤ 15) : C s (f i 16) (i ⋆ 14) ((i+1) ⋆ (i ⋆ 3)) := by
  have e := cong.symm.transport i
  rwa [ld,inc hs i hi] at e

/-- Change representatives at cutoff 16 before taking the next application. -/
private theorem fourth (h : 17 ≤ s) (hT : C s 17 T 12)
    (cong : C s 16 (1 ⋆ 3) 14) (live : f 3 16 < s) :
    f 4 16 < f 3 16 := by
  have hs : 9 ≤ s := by omega
  have l := low hs
  obtain ⟨x,t,_⟩ := lowT h hT
  obtain ⟨r,u,v⟩ := common hs
  have k : K < f 3 16 := by rw [← r]; exact strictAt _ (by decide) live
  have lt : 3 < K := by have := act_ge (by omega : 4 ≤ s) 1; omega
  have c := transport14 hs cong 3 (by decide)
  rw [(shared hs).2.2] at c
  have p : f (4 ⋆ T) 3 = K := (appRead s 4 T 2 l.j4_2 t).trans u
  have a : f (3 ⋆ 14) 3 = K :=
    (c.symm.read (x:=3) (by rw [p]; exact k)).symm.trans p
  have b := appRead s 3 14 4 r (Astra.delta h)
  have top : f ((3 ⋆ 14) ⋆ 5) K = f 3 16 := (appRead s _ 5 3 a v).trans b
  have bound := strictAt ((3 ⋆ 14) ⋆ 5) lt (s:=s) (by rw [top]; exact live)
  rw [top] at bound
  have e := appRead s 4 (T ⋆ 1) 2 l.j4_2 x
  rw [ld s 4 T 1,inc hs 4 (by decide)] at e
  rw [← e,← (c.appRight 5).read bound]
  exact bound

private theorem seventhThresh (hs : 9 ≤ s) : μ ≤ f (4 ⋆ 3) 2 := by
  have p := (Astra.links hs).2.2
  have q := (Astra.links hs).2.1
  have u : μ ≤ f 6 2 := by rw [← p]; exact act_mono (by decide)
  have t : μ ≤ f 5 2 := by rw [← q]; exact Nat.le_trans u (act_mono (by decide))
  have base : C s 2 1 (4 ⋆ 1) := by
    rw [inc hs 4 (by decide), C,Nat.min_eq_right (by omega : 2 ≤ s)]
  have b : C s μ 6 (4 ⋆ 2) := by
    have e := (base.transport 5).lower t
    rw [inc hs 5 (by decide)] at e
    have h4 : 4 ⋆ 1 = 5 := inc hs 4 (by decide)
    rw [← h4,← ld,inc hs 1 (by decide),h4] at e
    exact e
  have a : C s μ 7 (4 ⋆ 3) := by
    have z := (base.transport 6).lower u
    rw [inc hs 6 (by decide)] at z
    have w := b.app (C.refl s μ (4 ⋆ 1))
    rw [← ld,inc hs 2 (by decide)] at w
    exact Eq.trans z w
  apply Nat.le_of_not_gt
  intro bad
  have e := a.symm.read bad
  rw [e] at bad
  exact Nat.lt_irrefl _ bad

private theorem fifth (h : 17 ≤ s) (cong : C s 16 (1 ⋆ 3) 14) (live : f 4 16 < s) :
    f 5 μ < f 4 16 := by
  have hs : 9 ≤ s := by omega
  obtain ⟨_,u,v⟩ := common hs
  have k : K < f 4 16 := by rw [← u]; exact strictAt _ (by decide) live
  have d : f 5 2 < K := by
    rw [← v]
    exact strictAt _ (by decide) (by rw [v]; exact Nat.lt_trans k live)
  have t := appRead s 4 14 4 u (Astra.delta h)
  have cut := strictAt (4 ⋆ 14) d (s:=s) (by rw [t]; exact live)
  rw [t] at cut
  have e := (transport14 hs cong 4 (by decide)).read cut
  rw [act_intertwine] at e
  rw [e] at cut
  exact Nat.lt_of_le_of_lt (act_mono (seventhThresh hs)) cut

/-- A double application of the successor row at index 2. -/
private theorem square (hs : 9 ≤ s) {a : Nat} (ha : a ≤ 15)
    (hi : f a 1 = 3) (top : f a 3 < s) :
    f (a+1) (f (a+1) 2) < f a 3 := by
  have l := low hs
  have cut := l.sq.transport a
  rw [app_comp,inc hs a ha] at cut
  have hi' := appRead s a 3 1 hi l.j3_1
  have read := strictAt (a ⋆ 3) (by decide : 2 < 3) (s:=s) (by rw [hi']; exact top)
  rw [hi'] at read
  have eq := cut.symm.read read
  rw [act_comp] at eq
  rwa [← eq]

private theorem fourthAt3 (hs : 9 ≤ s) : f 4 3 = 4 := by
  have e := act_clip hs 4 3
  rw [act,Small.exactLookup _ _ (by decide),
      show v 9 (Small.lookup 4 (2^3)) = 4 by decide +kernel] at e
  omega

private theorem secondAt3 (hs : 9 ≤ s) : f 2 3 = 6 := by
  have e := act_clip hs 2 3
  rw [act,Small.exactLookup _ _ (by decide),
      show v 9 (Small.lookup 2 (2^3)) = 6 by decide +kernel] at e
  omega

/-- Keep P(U(6)) before weakening it to P(j(8)). -/
private theorem sixth (h : 17 ≤ s) (small : f 6 4 < K) (cap : f 5 10 < s) :
    f 6 (f 4 6) < f 5 10 := by
  have hs : 9 ≤ s := by omega
  have eq : 4 ⋆ 2 = 5 ⋆ 5 := by
    have e := ld s 4 1 1
    rw [inc hs 4 (by decide),inc hs 1 (by decide)] at e
    exact e
  have hit : f (5 ⋆ 5) 4 = f 4 6 := by
    rw [← eq]
    exact appRead s _ _ 3 (fourthAt3 hs) (secondAt3 hs)
  have top : f (5 ⋆ (1 ⋆ 5)) K = f 5 10 :=
    appRead s _ _ 3 (Astra.links hs).1 (firstFifth h)
  have g := strictAt (5 ⋆ (1 ⋆ 5)) small (s:=s) (by rw [top]; exact cap)
  rw [top,ld s 5 1 5,inc hs 5 (by decide)] at g
  change f (6 ⋆ (5 ⋆ 5)) (f 6 4) < f 5 10 at g
  rwa [act_intertwine,hit] at g

end Descent

/-- Only the first image of index 16 must be below the cap. -/
theorem descent {s : Nat} (live : act s 1 16 < s) : Descent s := by
  have h : 17 ≤ s := by
    apply Nat.le_of_not_gt
    intro e
    have t := act_mono (s:=s) (a:=1) (by omega : s ≤ 16)
    rw [act_top] at t
    omega
  have hs : 9 ≤ s := by omega
  have l := low hs
  have m := valueMu h
  have k := strictAt _ (by decide : 4 < 16) live
  obtain ⟨b,a⟩ := Descent.firstTwo h (jTwo h) live
  have c := Descent.fourth h (jTwo h) (jThree h) (by omega)
  have d := Descent.fifth h (jThree h) (by omega)
  have t := strictAt 5 (by omega : 10 < act s 7 2) (s:=s) (by omega)
  obtain ⟨e5,e6,e7⟩ := Astra.links hs
  have sg := strictAt 5 (by decide : 2 < 3) (s:=s) (by omega)
  have tg := strictAt 6 (by decide : 2 < 3) (s:=s) (by omega)
  have ug := strictAt 7 (by decide : 2 < 3) (s:=s) (by omega)
  have seven : act s 7 (act s 7 2) < act s 6 3 :=
    Descent.square hs (by decide) l.j6_1 (by omega)
  have six : act s 6 (act s 6 2) < act s 5 3 :=
    Descent.square hs (by decide) l.j5_1 (by omega)
  have le : 4 ≤ act s 6 2 := by omega
  have small : act s 6 4 < act s 1 4 := by
    rw [← e5]
    exact Nat.lt_of_le_of_lt (act_mono le) six
  exact ⟨m,by omega,by omega,by omega,seven,by omega,Descent.sixth h small (by omega),
    t,d,c,b,a,k⟩

#print axioms descent
end Fib16
