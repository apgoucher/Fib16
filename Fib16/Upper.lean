import Fib16.Grid
import Fib16.Descent

/-! Finite upper bound from Appendix G of Paper/Fib16.tex. The comparisons along the word
are weak until the final unsaturated bound. -/

set_option autoImplicit false
namespace Fib16
open Laver Astra Astra.Table

structure Upper (s : Nat) : Prop where
  r8r14 : act s 8 (act s 1 4) ≤ act s 14 (act s 1 4)
  r14r15 : act s 14 (act s 1 4) ≤ act s 15 (act s 1 4)
  r15lt : act s 15 (act s 1 4) < act s 1 (act s 1 (act s 1 16))
  r13eq : act s 14 (act s 7 2) = act s 13 (act s 1 4)
  r8eq : act s 9 (act s 7 2) = act s 8 (act s 1 4)
  j14eq : act s 14 16 = act s 7 2
  thetaLe : theta s ≤ act s 15 (act s 7 2)
  rLt : act s 15 (act s 7 2) < act s 15 (act s 1 4)
  valuation : v s (table s (table s (I s) 3) 2) = theta s

namespace Upper
variable {s : Nat}
local notation "f" => act s
local notation "j" => act s 1
local notation "K" => act s 1 4
local notation "μ" => act s 7 2
local notation "D" => act s 1 16
local notation "L" => act s 1 (act s 1 16)

private theorem rise (h : 9 ≤ s) (i : Nat) (hi : i ≤ 15)
    {x y : Nat} (b : f i x ≤ y) : f i (j x) ≤ f (i+1) y := by
  rw [← next h i x hi]
  exact act_mono b

private theorem fall (h : 9 ≤ s) (i : Nat) (hi : i ≤ 15)
    (b : L ≤ f i D) : f (i+1) L ≤ f i L := by
  rw [← next h i D hi]
  exact act_mono b

private structure Spine (s : Nat) : Prop where
  r8eq : act s 9 (act s 7 2) = act s 8 (act s 1 4)
  r13eq : act s 14 (act s 7 2) = act s 13 (act s 1 4)
  r8 : act s 8 (act s 1 4) ≤ act s 9 (act s 1 4)
  r9 : act s 9 (act s 1 4) ≤ act s 10 (act s 1 4)
  r10 : act s 10 (act s 1 4) ≤ act s 11 (act s 1 4)
  r11 : act s 11 (act s 1 4) ≤ act s 12 (act s 1 4)
  r12 : act s 12 (act s 1 4) ≤ act s 13 (act s 1 4)
  r13 : act s 13 (act s 1 4) ≤ act s 14 (act s 1 4)
  r14 : act s 14 (act s 1 4) ≤ act s 15 (act s 1 4)

private theorem spine (h : 17 ≤ s) (seven : f 7 μ < K) : Spine s := by
  have h9 : 9 ≤ s := by omega
  have l := low h9
  have m := Grid.mu17 h
  have w8 := Grid.j8_4 h
  have w9 := Grid.j9_2 h
  have w10 := Grid.j10_2 h
  have w12 : f 12 4 = μ := by
    simpa only [l.j11_1,l.j1_1,(Astra.lowChain h9).1] using next h9 11 1 (by decide)
  have w13 := (Astra.lowChain h9).2
  have u8 : f 8 μ = f 7 4 := by simpa only [l.j1_2] using next h9 7 2 (by decide)
  have u9 : f 9 4 = f 8 8 := by simpa only [l.j8_3,l.j1_3] using next h9 8 3 (by decide)
  have u10 : f 10 μ = f 9 4 := by simpa only [w9,l.j1_2] using next h9 9 2 (by decide)
  have u11 : f 11 μ = f 10 4 := by simpa only [w10,l.j1_2] using next h9 10 2 (by decide)

  have mk : μ ≤ K := Nat.le_trans (act_ge (act_le ..) 7) (Nat.le_of_lt seven)
  have a9 : f 9 4 ≤ K := by
    rw [u9]
    have a : f 8 8 ≤ f 8 μ := act_mono (by omega)
    have b : f 7 4 ≤ f 7 μ := act_mono (by omega)
    omega
  have a10 : f 10 4 ≤ K :=
    Nat.le_trans (act_mono (by omega : 4 ≤ μ)) (by rwa [u10])
  have a11 : f 11 4 ≤ K :=
    Nat.le_trans (act_mono (by omega : 4 ≤ μ)) (by rwa [u11])
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [w8] using next h9 8 4 (by decide)
  · simpa only [w13] using next h9 13 4 (by decide)
  · exact rise h9 8 (by decide) (Nat.le_trans (Nat.le_of_eq w8) mk)
  · exact rise h9 9 (by decide) a9
  · exact rise h9 10 (by decide) a10
  · exact rise h9 11 (by decide) a11
  · exact rise h9 12 (by decide) (Nat.le_trans (Nat.le_of_eq w12) mk)
  · exact rise h9 13 (by decide) (Nat.le_trans (Nat.le_of_eq w13) mk)
  · exact rise h9 14 (by decide) (by rw [Astra.delta h]; omega : f 14 4 ≤ K)

private theorem r813 (a : Spine s) : f 8 K ≤ f 13 K :=
  Nat.le_trans a.r8 (Nat.le_trans a.r9 (Nat.le_trans a.r10
    (Nat.le_trans a.r11 a.r12)))

/-- The finite orbit of zero under the action of the first row. -/
private def point (s : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => act s 1 (point s i)

/-- The small part of the first-row orbit needed for the relay at row 7. -/
private theorem orbit (h : 9 ≤ s) {n k : Nat} (small : n ≤ 14) (nk : n ≤ k) :
    f (n+1) (point s k) = point s (k+1) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rcases k with _ | k
    · omega
    have a := ih (by omega) (show n ≤ k by omega)
    have b := ih (by omega) (show n ≤ k+1 by omega)
    have e := next h (n+1) (point s k) (by omega)
    rw [a] at e
    exact e.trans b

/-- Reaching row seven gives the same lower bound at every following R_i. -/
private theorem relay (h : 17 ≤ s) (mk : μ ≤ K) (sm : f 7 μ < K)
    (small : f 5 μ ≤ D) : f 6 K ≤ D ∧ L ≤ f 7 D ∧ L ≤ f 8 K := by
  have h9 : 9 ≤ s := by omega
  have l := low h9
  have m := Grid.mu17 h
  have six : f 6 K = f 5 8 := by
    simpa only [(Astra.links h9).1,l.j1_3] using next h9 5 3 (by decide)
  have b : f 6 K ≤ D := by
    rw [six]
    exact Nat.le_trans (act_mono (by omega : 8 ≤ μ)) small
  have c : f 6 (j K) = j (j K) := by
    have e : point s 4 = K := by
      simp only [point,l.j1_0,l.j1_1,l.j1_2]
    rw [← e]
    exact orbit h9 (n:=5) (k:=5) (by decide) (by decide)
  have d : L ≤ f 7 D := calc
    _ ≤ j (j K) := act_mono (act_mono (by omega : 16 ≤ K))
    _ = f 6 (j K) := c.symm
    _ ≤ f 7 D := rise h9 6 (by decide) b
  refine ⟨b,d,Nat.le_trans d ?_⟩
  exact Nat.le_trans (act_mono (act_mono (by omega : 16 ≤ μ)))
    (rise h9 7 (by decide) (Nat.le_of_lt sm))

/-- After the relay all comparisons through the leftmost row are monotone.
The last strict comparison uses exactly the given unsaturated bound. -/
private theorem visible (h : 17 ≤ s) (live : j L < s) (a : Spine s)
    (kd : K < D) (d2 : f 2 16 ≤ D) (d3 : f 3 16 ≤ D)
    (d4 : f 4 16 ≤ D) (d5 : f 5 16 ≤ D)
    (l7 : L ≤ f 7 D) (r8 : L ≤ f 8 K) : f 15 K < j L := by
  have h9 : 9 ≤ s := by omega
  have kl := Nat.lt_of_lt_of_le kd (act_ge (act_le ..) 1)
  have e2 : f 2 D = L := next h9 1 16 (by decide)
  have e3 : f 3 L = j L := by
    calc
      _ = f 3 (f 2 D) := congrArg (f 3) e2.symm
      _ = f 2 L := next h9 2 D (by decide)
      _ = _ := next h9 1 D (by decide)
  have l2 := Nat.le_of_eq e2.symm
  have l3 : L ≤ f 3 D := Nat.le_trans l2 (rise h9 2 (by decide) d2)
  have l4 : L ≤ f 4 D := Nat.le_trans l3 (rise h9 3 (by decide) d3)
  have l5 : L ≤ f 5 D := Nat.le_trans l4 (rise h9 4 (by decide) d4)
  have l6 : L ≤ f 6 D := Nat.le_trans l5 (rise h9 5 (by decide) d5)
  have r9 := Nat.le_trans r8 a.r8
  have r10 := Nat.le_trans r9 a.r9
  have r11 := Nat.le_trans r10 a.r10
  have r12 := Nat.le_trans r11 a.r11
  have r13 := Nat.le_trans r12 a.r12
  have r14 := Nat.le_trans r13 a.r13

  have down : f 15 L ≤ j L := calc
    _ ≤ f 14 L := fall h9 14 (by decide) (Nat.le_trans r14 (act_mono (Nat.le_of_lt kd)))
    _ ≤ f 13 L := fall h9 13 (by decide) (Nat.le_trans r13 (act_mono (Nat.le_of_lt kd)))
    _ ≤ f 12 L := fall h9 12 (by decide) (Nat.le_trans r12 (act_mono (Nat.le_of_lt kd)))
    _ ≤ f 11 L := fall h9 11 (by decide) (Nat.le_trans r11 (act_mono (Nat.le_of_lt kd)))
    _ ≤ f 10 L := fall h9 10 (by decide) (Nat.le_trans r10 (act_mono (Nat.le_of_lt kd)))
    _ ≤ f 9 L := fall h9 9 (by decide) (Nat.le_trans r9 (act_mono (Nat.le_of_lt kd)))
    _ ≤ f 8 L := fall h9 8 (by decide) (Nat.le_trans r8 (act_mono (Nat.le_of_lt kd)))
    _ ≤ f 7 L := fall h9 7 (by decide) l7
    _ ≤ f 6 L := fall h9 6 (by decide) l6
    _ ≤ f 5 L := fall h9 5 (by decide) l5
    _ ≤ f 4 L := fall h9 4 (by decide) l4
    _ ≤ f 3 L := fall h9 3 (by decide) l3
    _ = _ := e3
  exact Nat.lt_of_lt_of_le (strictAt 15 kl (Nat.lt_of_le_of_lt down live)) down

/-- Final three sixes, then three and two. -/
theorem theta_value (h : 17 ≤ s) :
    v s (table s (table s (I s) 3) 2) = theta s := by
  have h9 : 9 ≤ s := by omega
  have l := low h9
  have g := Grid.vG h
  have x := act_fix_below s (G s) 1 (by omega)
  have y := act_fix_below s (G s) 3 (by omega)
  have b1 : f (H s) 1 = 3 := (appRead s (G s) 6 1 x l.j6_1).trans y
  have b3 : f (H s) 3 = theta s := appRead s (G s) 6 3 y (Astra.links h9).2.1
  have c3 : f (I s) 3 = theta s := (appRead s (H s) 6 1 b1 l.j6_1).trans b3
  have e : v s 6 = 1 := by
    have u := v_clip h9 6
    rw [show v 9 6 = 1 by decide] at u
    omega
  have c : v s (I s) = 3 := by rw [I,act_spec,e,b1]
  rw [act_spec,l.v2]
  exact (appRead s (I s) 3 1 (act_fix_below s (I s) 1 (by omega)) l.j3_1).trans c3

/-- Each read through a nine is bounded by an input on the previous row. -/
private theorem word (h : 17 ≤ s) (a : Spine s) (kd : K < D)
    (small : f 5 μ ≤ D) (six : f 6 K ≤ D) (r8 : L ≤ f 8 K) :
    theta s ≤ f 15 μ := by
  have h9 : 9 ≤ s := by omega
  have mk := Grid.muK h
  have m := Grid.mu17 h
  have ms := Nat.le_trans (act_ge (act_le ..) 7) (Grid.sevenMu h)
  have sk : f 5 2 ≤ K := by
    have e : f 5 2 ≤ f 5 3 := act_mono (by decide)
    rwa [(Astra.links h9).1] at e
  have n9 := Grid.j9_2 h
  have small9 (i : Nat) (b : i ≤ 8) : f 9 i ≤ f 8 K := by
    rw [← a.r8eq]
    exact act_mono (by omega)
  have z : f 8 K ≤ f (Z s) 8 := calc
    _ ≤ f 13 K := r813 a
    _ = f 14 μ := a.r13eq.symm
    _ ≤ f 14 (f 5 2) := act_mono ms
    _ = _ := (appRead s 14 5 2 (Grid.j14_2 h) rfl).symm
  have u : f 8 K ≤ f (U s) 6 := calc
    _ ≤ f (Z s) 8 := z
    _ ≤ f (Z s) μ := act_mono (by omega)
    _ = _ := (appRead s (Z s) 9 2 (Grid.z2 h) n9).symm

  have x : f 8 K ≤ f (X2 s) 2 := by
    rw [Grid.x2_2 h]
    exact Nat.le_trans u (act_mono (by omega))
  have y : f 8 K ≤ f (X3 s) 2 := by rwa [Grid.x3_2 h]
  have w : f 8 K ≤ f (X4 s) 2 := by rwa [Grid.x4_2 h]
  have mb : μ ≤ f 8 K := Nat.le_trans mk
    (Nat.le_trans (Nat.le_of_lt kd) (Nat.le_trans (act_ge (act_le ..) 1) r8))
  have dv : D ≤ f (V s) 5 := by
    rw [Grid.v5 h]
    exact Nat.le_trans (act_ge (act_le ..) 1) (Nat.le_trans r8 w)
  have sq : f 5 2 ≤ f (Q s) 5 := calc
    _ ≤ K := sk
    _ ≤ D := Nat.le_of_lt kd
    _ ≤ f (V s) 5 := dv
    _ ≤ f (V s) μ := act_mono (by omega)
    _ = _ := (appRead s (V s) 9 2 (Grid.v2 h) n9).symm
  have sv : f 6 5 ≤ f (V s) 5 :=
    Nat.le_trans (act_mono (by omega : 5 ≤ K)) (Nat.le_trans six dv)
  have rt : f 15 μ = f 14 D := by
    simpa only [Grid.j14_16 h] using next h9 14 16 (by decide)
  calc
    theta s ≤ f (G s) (f (Q s) 5) := act_mono sq
    _ = f (Q s) (f 6 5) := act_intertwine s (Q s) 6 5
    _ ≤ f (Q s) (f (V s) 5) := act_mono sv
    _ = f (V s) (f 9 5) := act_intertwine s (V s) 9 5

    _ ≤ f (V s) (f (X4 s) 2) := act_mono (Nat.le_trans (small9 5 (by decide)) w)
    _ = f (X4 s) μ := appRead s (X4 s) 9 2 rfl n9
    _ ≤ f (X4 s) (f (X3 s) 2) := act_mono (Nat.le_trans mb y)
    _ = f (X3 s) μ := appRead s (X3 s) 9 2 rfl n9
    _ ≤ f (X3 s) (f (X2 s) 2) := act_mono (Nat.le_trans mb x)
    _ = f (X2 s) μ := appRead s (X2 s) 9 2 rfl n9
    _ ≤ f (X2 s) (f (U s) 6) := act_mono (Nat.le_trans mb u)
    _ = f (U s) (f 9 6) := act_intertwine s (U s) 9 6
    _ ≤ f (U s) (f (Z s) 8) := act_mono (Nat.le_trans (small9 6 (by decide)) z)
    _ = f (Z s) (f 9 8) := act_intertwine s (Z s) 9 8

    _ ≤ f (Z s) (f 14 μ) := act_mono (Nat.le_trans (small9 8 (by decide))
        (Nat.le_trans (r813 a) (Nat.le_of_eq a.r13eq.symm)))
    _ = f 14 (f 5 μ) := act_intertwine s 14 5 μ
    _ ≤ f 14 D := act_mono small
    _ = f 15 μ := rt.symm

end Upper

/-- The uniform arithmetic bound using a single finite table. -/
theorem upper {s : Nat} (live : act s 1 (act s 1 (act s 1 16)) < s) : Upper s := by
  have p : act s 1 16 < s := Nat.lt_of_le_of_lt
    (Nat.le_trans (act_ge (act_le ..) 1) (act_ge (act_le ..) 1)) live
  have d := descent p
  have h : 17 ≤ s := Nat.le_trans d.mu17 (act_le ..)
  have a := Upper.spine h d.sevenK
  have mk := Nat.lt_trans d.muTau (Nat.lt_trans d.tauSigma d.sigmaK)
  have small := Nat.le_of_lt (Nat.lt_trans d.descent5
    (Nat.lt_trans d.descent4 (Nat.lt_trans d.descent3 d.descent2)))
  obtain ⟨six,l7,r8⟩ := Upper.relay h (Nat.le_of_lt mk) d.sevenK small
  have d2 := Nat.le_of_lt d.descent2
  have d3 := Nat.le_trans (Nat.le_of_lt d.descent3) d2
  have d4 := Nat.le_trans (Nat.le_of_lt d.descent4) d3
  have d5 := Nat.le_trans (act_mono (Nat.le_trans (by decide : 16 ≤ 17) d.mu17)) small
  have r15 := Upper.visible h live a d.K16 d2 d3 d4 d5 l7 r8
  exact ⟨Nat.le_trans (Upper.r813 a) a.r13,a.r14,r15,a.r13eq,a.r8eq,Grid.j14_16 h,
    Upper.word h a d.K16 small six r8,strictAt 15 mk (Nat.lt_trans r15 live),
    Upper.theta_value h⟩

#print axioms upper
end Fib16

