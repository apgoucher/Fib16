import Fib16.Machine

/-! The successive Fibonacci blocks, in top-first order. -/
set_option autoImplicit false
namespace Fib16
open Hist

def expand (W a b : Nat) (xs : List Nat) : List Nat :=
  if b < W then
    if 0 < a ∧ a + b ≤ W then expand W b (a+b) (List.replicate a b ++ xs)
    else List.replicate (a+1) b ++ xs
  else xs
termination_by W-b
decreasing_by omega

def seed (W : Nat) := expand W 3 6 [3,2]

theorem expand_step {W a b : Nat} (ha : 0 < a) (h : a+b ≤ W) (xs : List Nat) :
    expand W a b xs = expand W b (a+b) (List.replicate a b ++ xs) := by
  rw [expand, ite_eq_left (show b < W by omega), ite_eq_left ⟨ha,h⟩]

theorem expandSpec {W a b : Nat} {xs : List Nat} (ha : 2 ≤ a) (hb : a < b)
    (h : b ≤ W) (hv : Valid a xs) (hl : xs.length + 4 = b) :
    Valid (W-1) (expand W a b xs) ∧ (expand W a b xs).length ≤ 2*W := by
  rw [expand]
  split
  · split
    · apply expandSpec (by omega) (by omega) (by omega)
      · exact repeatValid (by omega) (by omega) (hv.raise (by omega)) _
      · simp only [List.length_append,List.length_replicate]
        omega
    · refine ⟨repeatValid (by omega) (by omega) (hv.raise (by omega)) _,?_⟩
      simp only [List.length_append,List.length_replicate]
      omega
  · exact ⟨hv.raise (by omega),by omega⟩
termination_by W-b
decreasing_by omega

theorem seedSpec {W : Nat} (hw : 6 ≤ W) :
    Valid (W-1) (seed W) ∧ (seed W).length ≤ 2*W :=
  expandSpec (a:=3) (b:=6) (xs:=[3,2]) (by decide) (by decide) hw
    (by simp [Valid]) rfl

theorem seedValid {W : Nat} (hw : 6 ≤ W) : Valid (W-1) (seed W) := (seedSpec hw).1
theorem seedLength {W : Nat} (hw : 6 ≤ W) : (seed W).length ≤ 2*W := (seedSpec hw).2

theorem expandSuffix (W a b : Nat) (xs : List Nat) :
    ∃ u, expand W a b xs = u ++ xs := by
  rw [expand]
  split
  · split
    · obtain ⟨u,hu⟩ := expandSuffix W b (a+b) (List.replicate a b ++ xs)
      exact ⟨u ++ List.replicate a b,by rw [hu,List.append_assoc]⟩
    · exact ⟨_,rfl⟩
  · exact ⟨[],rfl⟩
termination_by W-b
decreasing_by omega

end Fib16
