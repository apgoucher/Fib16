import Fib16.Threshold
import Fib16.Success
import Fib16.Time
import Fib16.Run

/-!
# Machine 227683 from blank

The three proof arguments are precisely the successive finite period
thresholds required to define q(q(q(17))). The corresponding thresholds
from 16 are conclusions. Rad.First counts the final transition.
-/
set_option autoImplicit false
namespace Fib16
open Astra Laver

/-- The runtime argument in one ordinary table with a visible third iterate. -/
theorem finiteBound {s : Nat} (hs : 17 ≤ s)
    (live : act s 1 (act s 1 (act s 1 16)) < s) :
    ∃ t, Rad.First machine (Rad.start (by decide)) t ∧
      act s 1 (act s 1 (act s 1 15)) + 1 < t ∧ t < s := by
  obtain ⟨k,hk,lo,hi,ok,before⟩ := firstTrial hs live
  obtain ⟨t,halt,kt,steps⟩ := runBound hk ok before
  have u := upper live
  have lower := Nat.lt_of_lt_of_le (Fib16.adjacent live) u.r8r14
  have cap := Nat.lt_trans u.r15lt live
  have budget := timeBound hs cap (Nat.le_trans hi (Nat.succ_le_succ u.thetaLe))
  exact ⟨t,halt,Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt lower lo) kt,
    Nat.lt_of_le_of_lt (Nat.le_trans steps budget) cap⟩

/-- If the third iterate at 17 exists, so does the third iterate at 16,
and 227683 first halts strictly between them. -/
theorem halts227683 (p1 : Reaches 17) (p2 : Reaches (q 17 p1))
    (p3 : Reaches (q _ p2)) :
    ∃ (d1 : Reaches 16) (d2 : Reaches (q 16 d1)) (d3 : Reaches (q _ d2))
      (t : Nat), Rad.First machine (Rad.start (by decide)) t ∧
        q _ d3 < t ∧ t < q _ p3 := by
  obtain ⟨d1,d2,d3,hs,live,eq⟩ := thresholds p1 p2 p3
  obtain ⟨t,halt,lo,hi⟩ := finiteBound hs live
  exact ⟨d1,d2,d3,t,halt,eq.symm ▸ lo,hi⟩

/-- The graph of the partial function q ∘ q ∘ q. -/
def Third (n s : Nat) : Prop :=
  ∃ (a : Reaches n) (b : Reaches (q _ a)) (c : Reaches (q _ b)), q _ c = s

/-- Single-hypothesis form. The start is the all-zero tape in export state A. -/
theorem fromThird {s : Nat} (upperHit : Third 17 s) :
    ∃ l t, Third 16 l ∧ Rad.First machine (Rad.start (by decide)) t ∧ l < t ∧ t < s := by
  obtain ⟨a,b,c,rfl⟩ := upperHit
  obtain ⟨d,e,f,t,h,lo,hi⟩ := halts227683 a b c
  exact ⟨_,t,⟨d,e,f,rfl⟩,h,lo,hi⟩

theorem bb16 {s : Nat} (upperHit : Third 17 s) :
    ∃ l, Third 16 l ∧ l < Rad.BB 16 := by
  obtain ⟨l,t,h,halt,lo,_⟩ := fromThird upperHit
  exact ⟨l,h,Nat.lt_of_lt_of_le lo (Rad.le_BB ⟨by decide,machine,halt⟩)⟩

#print axioms transcription
#print axioms halts227683
#print axioms fromThird
#print axioms bb16
end Fib16
