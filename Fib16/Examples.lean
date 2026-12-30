import Fib16.Seed

/-! Check the refill words printed in the README against the stack encoding.
The tape runs left to right here. The Lean list in Hist.word runs right to left.
The leading Y is stored separately in cfgW. The final Y is removed by trimAtom.
-/
set_option autoImplicit false
namespace Fib16.Examples

abbrev X := true
abbrev Y := false

/-- At the end of a refill, before P erases one Y. -/
def tape (w : Nat) := Y :: (Hist.word w (seed w)).reverse

/-- Run lengths of the regular blocks Y^a X^b used in the examples. -/
def blocks : List (Nat × Nat) :=
  [(3,3), (3,6), (6,9), (9,15), (15,24), (24,39), (39,63), (63,102), (102,165)]

/-- The word after trimming has a fixed start, a prefix of the block list,
one extra X, and the remaining Ys. -/
def word (n tail : Nat) :=
  [Y,X,Y,X] ++
    ((blocks.take n).flatMap fun (a,b) => List.replicate a Y ++ List.replicate b X) ++
    [X] ++ List.replicate tail Y

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem width10  : tape 10  = word 2  0 ++ [Y] := by decide +kernel
theorem width20  : tape 20  = word 3  4 ++ [Y] := by decide +kernel
theorem width40  : tape 40  = word 5  0 ++ [Y] := by decide +kernel
theorem width80  : tape 80  = word 6 16 ++ [Y] := by decide +kernel
theorem width160 : tape 160 = word 7 57 ++ [Y] := by decide +kernel
theorem width320 : tape 320 = word 9 52 ++ [Y] := by decide +kernel

end Fib16.Examples
