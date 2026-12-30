import Fib16.Cut
import Fib16.Grid
import Fib16.Upper
import Fib16.LastRow
import Fib16.Cycles

/-! Bridge between the actual mixed-width seed and the finite grid. -/
set_option autoImplicit false
namespace Fib16
open Laver Astra Astra.Table

theorem smallRetry {k : Nat} (hk : 1 ≤ k) (h : k ≤ 6) :
    mixFold (5*2^k) (seed (5*2^k)) = 0 := by
  have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Small.zero10
  · exact Small.zero20
  · exact Small.zero40
  · exact Small.zero80
  · exact Small.zero160
  · exact Small.zero320

theorem seed_suffix {W : Nat} (hw : 165 ≤ W) : ∃ u, seed W = u ++ seedTail := by
  unfold seed
  iterate 7 rw [expand_step (by decide) (by omega)]
  obtain ⟨u,hu⟩ := expandSuffix W 102 165
    (List.replicate 63 102 ++ (List.replicate 39 63 ++ (List.replicate 24 39 ++
    (List.replicate 15 24 ++ (List.replicate 9 15 ++ (List.replicate 6 9 ++
    (List.replicate 3 6 ++ [3,2])))))))
  refine ⟨u ++ List.replicate 62 102,?_⟩
  rw [hu,List.append_assoc]
  rfl

def toH := List.replicate 5 15 ++ List.replicate 6 9 ++ [6,6]

theorem fixed_split : cutFixed = toH ++ [6,3,2] := by rfl

variable {s k : Nat}
theorem foldH (s : Nat) : toH.foldl (table s) 0 = H s := by
  have z : [15,15,15,15,15].foldl (table s) 0 = Z s := by
    have e : table s 0 15 = table s 14 1 := by rw [table_one,table_zero]
    simp only [List.foldl_cons, List.foldl_nil, e, Z]
    rw [table_step s 14 4,table_step s 14 3,table_step s 14 2,table_step s 14 1]
  change ([15,15,15,15,15] ++ [9,9,9,9,9,9,6,6]).foldl (table s) 0 = H s
  rw [List.foldl_append,z]
  rfl

theorem folded (u : Upper s) :
    v s (cutFixed.foldl (table s) 0) = theta s := by
  rw [fixed_split,List.foldl_append,foldH s]
  exact u.valuation

theorem wide (hk : 7 ≤ k) : 165 ≤ 5 * 2^k :=
  Nat.le_trans (by decide : 165 ≤ 5 * 2^7)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk))

theorem intermediate {k : Nat} (hs : 17 ≤ s) (hk : 7 ≤ k)
    (lo : k ≤ act s 14 (act s 1 4)) (h : act s 14 (act s 1 4) < s)
    (lim : k ≤ act s 15 (act s 1 4)) :
    ∃ y, y < 5 * 2^k ∧ y % 2^k = 2^k - 26 ∧
      mixFold (5*2^k) (seed (5*2^k)) =
        op (5*2^k) (op (5*2^k) (op (5*2^k) y 6) 3) 2 := by
  obtain ⟨u,hu⟩ := seed_suffix (wide hk)
  rw [hu, seedTail_eq, fixed_split, ← List.append_assoc, ← List.append_assoc]
  let xs := u ++ cutPart ++ toH
  have hw : 0 < 5 * 2^k := Nat.lt_of_lt_of_le (by decide) (wide hk)
  refine ⟨mixFold (5*2^k) xs, ?_, ?_, ?_⟩
  · suffices ∀ (l : List Nat) (x : Nat), x < 5*2^k →
        l.foldl (op (5*2^k)) x < 5*2^k from this xs _ hw
    intro l
    induction l with
    | nil => exact fun _ hx => hx
    | cons a l ih => exact fun x _ => ih _ (op_lt hw x a)
  · rw [projectFold hw (Nat.dvd_mul_left _ _), cut_project (by omega) lim u toH, foldH s]
    exact lastRowSix (Nat.le_trans lo (Nat.le_of_lt h)) hk (Grid.vG hs)
      (Nat.le_trans lo (Nat.le_of_lt (Grid.g5 hs h)))
  · rw [mixFold,List.foldl_append]
    rfl

end Fib16
