import Fib16.Tables.Readings

/-!
# The Fibonacci stack has a uniform cutoff

The stack is in top-first order. Work in one ambient ordinary table,
and project only after reducing the variable part of the stack.
See Appendix E of Paper/Fib16.tex.
-/

set_option autoImplicit false
namespace Fib16
open Laver Astra.Table

/-- A projection commutes with every step of a left fold. -/
theorem projectWord {r s : Nat} (h : r ≤ s) (w : List Nat) (x : Nat) :
    w.foldl (table s) x % 2^r = w.foldl (table r) (x % 2^r) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => simp only [List.foldl_cons, ih, project h, table_mod_left]

def seedTail : List Nat :=
  [102] ++ List.replicate 39 63 ++ List.replicate 24 39 ++ List.replicate 15 24 ++
    List.replicate 9 15 ++ List.replicate 6 9 ++ List.replicate 3 6 ++ [3,2]

def cutPart : List Nat :=
  [102] ++ List.replicate 39 63 ++ List.replicate 24 39 ++ List.replicate 15 24 ++
    List.replicate 4 15

def cutFixed : List Nat :=
  List.replicate 5 15 ++ List.replicate 6 9 ++ List.replicate 3 6 ++ [3,2]

theorem seedTail_eq : seedTail = cutPart ++ cutFixed := by decide +kernel

/-- The part through thirteen of the twenty-fours. -/
def cutReset : List Nat :=
  [102] ++ List.replicate 39 63 ++ List.replicate 24 39 ++ List.replicate 13 24

private theorem resetFirst (x : Nat) : table 6 (table 6 x 102) 63 = 63 := by
  let y := table 6 x 102
  let z := table 6 y 63
  have even : 1 ≤ v 6 y := by
    change 1 ≤ v 6 (table 6 x 102)
    rw [act_spec, show v 6 102 = 1 by decide]
    exact act_ge (by decide) _
  have odd : v 6 (y+1) = 0 := by
    have h := (le_v (by decide : 1 ≤ 6) y).mp even
    have h' := le_v (by decide : 1 ≤ 6) (y+1)
    omega
  have zero : table 6 z (y+1) = 0 := by
    change table 6 (table 6 y 63) (y+1) = 0
    rw [← table_step, ← table_mod_right 6 y (63+1),
      show (63+1) % 2^6 = 0 by decide, table_col_zero]
  have one : table 6 z 1 = 0 := by
    have p := congrArg (v 6) zero
    rw [act_spec, odd, show v 6 0 = 6 by decide] at p
    change v 6 (table 6 z 1) = 6 at p
    have q := (v_top ..).mp p
    rwa [Nat.mod_eq_of_lt (table_lt ..)] at q
  have small : z < 2^6 := table_lt ..
  rw [table_one] at one
  change z = 63
  omega

private theorem lookupSix :
    table 6 = fun a b => Small.lookup (a % 64) b % 64 := by
  funext a b
  rw [← table_mod_left 6 a b, ← project (by decide : 6 ≤ 9),
    Small.exactLookup _ _ (by have := Nat.mod_lt a (by decide : 0 < 2^6); omega)]

private theorem resetEnd :
    (List.replicate 38 63 ++ List.replicate 24 39 ++ List.replicate 13 24).foldl
      (table 6) 63 = 0 := by
  rw [lookupSix]
  decide +kernel

theorem cut_reset (x : Nat) : cutReset.foldl (table 6) x = 0 := by
  rw [show cutReset = 102 :: 63 :: (List.replicate 38 63 ++ List.replicate 24 39 ++
    List.replicate 13 24) by decide +kernel, List.foldl_cons, List.foldl_cons, resetFirst]
  exact resetEnd

variable {s : Nat}

private theorem readAtNine (h : 9 ≤ s) (a x y : Nat) (ha : a < 512)
    (hy : y < 9) (p : v 9 (Small.lookup a (2^x)) = y) : act s a x = y := by
  have hr := act_clip h a x
  conv at hr => lhs; unfold act; rw [Small.exactLookup _ _ ha]
  omega

private theorem inc31 (h : 9 ≤ s) (a : Nat) (ha : a ≤ 31) :
    table s a 1 = a+1 := by
  have : 512 ≤ 2^s := Nat.pow_le_pow_right (n := 2) (by decide) h
  rw [table_one, Nat.mod_eq_of_lt (by omega : a+1 < 2^s)]

private theorem next31 (h : 9 ≤ s) (a i : Nat) (ha : a ≤ 31) :
    act s (a+1) (act s a i) = act s a (act s 1 i) := by
  have e := act_intertwine s a 1 i
  rwa [inc31 h a ha] at e

theorem cut15_four (h : 9 ≤ s) : act s 15 4 = 8 :=
  readAtNine h 15 4 8 (by decide) (by decide) (by decide +kernel)

theorem cut16_eight (h : 9 ≤ s) : act s 16 8 = act s 15 (act s 1 4) := by
  simpa only [cut15_four h] using next31 h 15 4 (by decide)

theorem cut17_three (h : 9 ≤ s) : act s 17 3 = act s 16 8 := by
  have f := readAtNine h 16 3 3 (by decide) (by decide) (by decide +kernel)
  simpa only [f, (low h).j1_3] using next31 h 16 3 (by decide)

/-- A weak row chain. No visibility of any large action is needed. -/
private theorem chain (h : 9 ≤ s) :
    act s 29 2 ≤ act s 24 5 ∧
    ∀ a, 17 ≤ a → a ≤ 29 → act s 29 2 ≤ act s a 4 := by
  let d := act s 29 2
  have step (a i y : Nat) {b j : Nat} (prev : d ≤ act s (a+1) b)
      (ji : act s 1 i = j) (ha : a ≤ 31) (hy : y < 9)
      (read : v 9 (Small.lookup a (2^i)) = y) (by' : b ≤ y) : d ≤ act s a j := by
    have e := next31 h a i ha
    rw [ji, readAtNine h a i y (by omega) hy read] at e
    rw [← e]
    exact Nat.le_trans prev (act_mono by')
  have j1 := (low h).j1_1
  have j2 := (low h).j1_2
  have q29 : d ≤ act s 29 2 := Nat.le_refl _
  have q28 := step 28 2 5 q29 j2 (by decide) (by decide) (by decide +kernel) (by decide)
  have q27 := step 27 1 5 q28 j1 (by decide) (by decide) (by decide +kernel) (by decide)
  have q26 := step 26 1 2 q27 j1 (by decide) (by decide) (by decide +kernel) (by decide)
  have q25 := step 25 1 2 q26 j1 (by decide) (by decide) (by decide +kernel) (by decide)
  have q24 := step 24 2 2 q25 j2 (by decide) (by decide) (by decide +kernel) (by decide)
  have q23 := step 23 1 5 q24 j1 (by decide) (by decide) (by decide +kernel) (by decide)
  have q22 := step 22 1 3 q23 j1 (by decide) (by decide) (by decide +kernel) (by decide)
  have q21 := step 21 1 3 q22 j1 (by decide) (by decide) (by decide +kernel) (by decide)
  have q20 := step 20 2 3 q21 j2 (by decide) (by decide) (by decide +kernel) (by decide)
  have q19 := step 19 2 5 q20 j2 (by decide) (by decide) (by decide +kernel) (by decide)
  have q18 := step 18 2 5 q19 j2 (by decide) (by decide) (by decide +kernel) (by decide)
  have q17 := step 17 2 5 q18 j2 (by decide) (by decide) (by decide +kernel) (by decide)
  refine ⟨Nat.le_trans q24 (act_mono (by decide)), ?_⟩
  intro a lo hi
  have raise2 {n : Nat} (u : d ≤ act s n 2) : d ≤ act s n 4 :=
    Nat.le_trans u (act_mono (by decide))
  have cases : a=17 ∨ a=18 ∨ a=19 ∨ a=20 ∨ a=21 ∨ a=22 ∨ a=23 ∨ a=24 ∨ a=25 ∨
      a=26 ∨ a=27 ∨ a=28 ∨ a=29 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact q17
  · exact q18
  · exact q19
  · exact q20
  · exact raise2 q21
  · exact raise2 q22
  · exact raise2 q23
  · exact q24
  · exact raise2 q25
  · exact raise2 q26
  · exact raise2 q27
  · exact q28
  · exact raise2 q29

private theorem walk (h : 9 ≤ s) (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 14) :
    C s (act s 29 2) (table s 16 i) (16+i) := by
  have e : C s 4 17 1 := by
    unfold C
    rw [Nat.min_eq_right (show 4 ≤ s by omega)]
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases z : i = 0
    · subst i
      rw [inc31 h 16 (by decide)]
      exact C.refl ..
    have u := (ih (by omega) (by omega)).app (C.refl s (act s 29 2) 17)
    have w := (e.transport (16+i)).lower ((chain h).2 (16+i) (by omega) (by omega))
    rw [inc31 h (16+i) (by omega)] at w
    rw [table_step]
    exact Eq.trans u w

/-- Row 30 is a useful intermediary even when its reading is capped. -/
theorem cut24_bound (h : 9 ≤ s) : act s 15 (act s 1 4) ≤ act s 24 5 := by
  rw [← cut16_eight h]
  have e : act s 29 2 = act s 30 5 := by
    have f := readAtNine h 29 1 5 (by decide) (by decide) (by decide +kernel)
    simpa only [f, (low h).j1_1] using (next31 h 29 1 (by decide)).symm
  apply Nat.le_trans _ (chain h).1
  by_cases unsat : act s 30 2 < s
  · have lt : act s 30 2 < act s 29 2 := by
      rw [e]
      exact act_strict unsat (by decide)
    have eq := (walk h 14 (by decide) (by decide)).symm.read lt
    have f := readAtNine h 16 2 2 (by decide) (by decide) (by decide +kernel)
    have g := readAtNine h 14 2 8 (by decide) (by decide) (by decide +kernel)
    rw [appRead s 16 14 2 f g] at eq
    rw [← eq]
    exact Nat.le_of_lt lt
  · have le : act s 30 2 ≤ act s 29 2 := by
      rw [e]
      exact act_mono (by decide)
    have := act_le s 16 8
    omega

/-- From an order-six zero, two copies of 24 and four copies of 15
    give a zero through the required cutoff. -/
private theorem cut_six (h : 9 ≤ s) (L : Nat) (vL : 6 ≤ v s L) :
    min s (act s 15 (act s 1 4) + 1) ≤
      v s ([24,24,15,15,15,15].foldl (table s) L) := by
  have v24 : v s 24 = 3 := by
    have e := v_clip h 24
    rw [show v 9 24 = 3 by decide] at e
    omega
  have v15 : v s 15 = 0 := by
    have e := v_clip h 15
    rw [show v 9 15 = 0 by decide] at e
    omega
  have a24 := readAtNine h 24 3 5 (by decide) (by decide) (by decide +kernel)
  have a15 := readAtNine h 15 0 4 (by decide) (by decide) (by decide +kernel)
  let A := table s L 24
  let B := table s A 24
  have f := act_fix_below s L
  have hA3 : act s A 3 = 5 :=
    (appRead s L 24 3 (f 3 (by omega)) a24).trans (f 5 (by omega))
  have hA5 : act s A 5 = act s L (act s 24 5) :=
    appRead s L 24 5 (f 5 (by omega)) rfl
  have vB : v s B = 5 := by
    unfold B
    rw [act_spec, v24, hA3]
  have hB5 : act s 15 (act s 1 4) ≤ act s B 5 := by
    rw [show act s B 5 = act s A 5 from appRead s A 24 3 hA3 a24, hA5]
    exact Nat.le_trans (cut24_bound h) (act_ge (act_le ..) _)
  let D₁ := table s B 15
  let D₂ := table s D₁ 15
  let D₃ := table s D₂ 15
  have g := act_fix_below s B
  have one0 : act s D₁ 0 = 4 :=
    (appRead s B 15 0 (g 0 (by omega)) a15).trans (g 4 (by omega))
  have one4 : act s D₁ 4 = act s B 8 := appRead s B 15 4 (g 4 (by omega)) (cut15_four h)
  have vD₂ : v s D₂ = 4 := by
    unfold D₂
    rw [act_spec, v15, one0]
  have two4 : act s D₂ 4 = act s D₁ 4 := appRead s D₁ 15 0 one0 a15
  have three0 : act s D₃ 0 = act s D₂ 4 :=
    appRead s D₂ 15 0 (act_fix_below _ _ _ (by omega)) a15
  change min s (act s 15 (act s 1 4) + 1) ≤ v s (table s D₃ 15)
  rw [act_spec, v15, three0, two4, one4]
  by_cases hs : act s B 5 < s
  · have := act_strict hs (by decide : 5 < 8)
    omega
  · have := act_mono (s:=s) (a:=B) (by decide : 5 ≤ 8)
    omega

theorem cut_bound (h : 9 ≤ s) (x : Nat) :
    min s (act s 15 (act s 1 4) + 1) ≤ v s (cutPart.foldl (table s) x) := by
  have h6 : 6 ≤ s := by omega
  have reset : 6 ≤ v s (cutReset.foldl (table s) x) := by
    rw [le_v h6, Nat.dvd_iff_mod_eq_zero, projectWord h6, cut_reset]
  rw [show cutPart = cutReset ++ [24,24,15,15,15,15] by decide +kernel, List.foldl_append]
  exact cut_six h _ reset

variable {k : Nat}

/-- Project after discarding the accumulator through the fourth 15.
    The lists before and after the cutoff are completely arbitrary. -/
theorem cut_project_strong (h : 9 ≤ s) (hk : k ≤ min s (act s 15 (act s 1 4) + 1))
    (u p : List Nat) :
    (u ++ cutPart ++ p).foldl (table k) 0 = p.foldl (table s) 0 % 2^k := by
  have ks : k ≤ s := Nat.le_trans hk (Nat.min_le_left ..)
  have reset : (u ++ cutPart).foldl (table s) 0 % 2^k = 0 := by
    rw [List.foldl_append, ← Nat.dvd_iff_mod_eq_zero, ← le_v ks]
    exact Nat.le_trans hk (cut_bound h _)
  rw [projectWord ks, Nat.zero_mod] at reset
  rw [List.foldl_append, reset, projectWord ks, Nat.zero_mod]

theorem cut_project (h : 9 ≤ s) (hk : k ≤ act s 15 (act s 1 4)) (u p : List Nat) :
    (u ++ cutPart ++ p).foldl (table k) 0 = p.foldl (table s) 0 % 2^k := by
  have := act_le s 15 (act s 1 4)
  exact cut_project_strong h (by omega) u p

theorem seedTail_project (h : 9 ≤ s) (hk : k ≤ act s 15 (act s 1 4)) (u : List Nat) :
    (u ++ seedTail).foldl (table k) 0 = cutFixed.foldl (table s) 0 % 2^k := by
  rw [seedTail_eq, ← List.append_assoc]
  exact cut_project h hk u cutFixed

end Fib16
