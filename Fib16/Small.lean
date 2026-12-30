import Fib16.Tables.Packed
import Fib16.Seed
import Fib16.Fold

/-! Use the same cycle checker as for the ordinary table of order nine
to evaluate a complete stack at each of the six small mixed widths. -/
set_option autoImplicit false
namespace Fib16.Small
abbrev Cycles := Laver.Cycles
end Fib16.Small

namespace Laver.Cycles
open Fib16
variable (c : Cycles)

theorem fold (ok : c.check = true) (xs : List Nat) :
    mixFold c.width xs = xs.foldl c.read 0 := by
  have hw : 0 < c.width := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ok).1
  suffices ∀ x < c.width, xs.foldl (op c.width) x = xs.foldl c.read x from this 0 hw
  induction xs with
  | nil => intros; rfl
  | cons a xs ih =>
    intro x hx
    rw [List.foldl_cons, List.foldl_cons, ih _ (op_lt hw _ _), c.exactRead ok _ hx]

end Laver.Cycles
