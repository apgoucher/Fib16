import Fib16.Tables.Powers
import Fib16.Values

/-! A single application of the four self-powers in Fib16.Tables.Powers
absorbs the full run at a Fibonacci width. See Appendix H of Paper/Fib16.tex. -/
set_option autoImplicit false
namespace Fib16
open Laver Astra Astra.Table

/-- Transfer the four jumps along the table product of 15 and 8.
All intermediate comparisons are weak up to the final visibility check. -/
theorem timePowers {s : Nat} (h : 17 ≤ s) (cap : act s 15 (act s 1 4) < s) :
    powers 4 (act s 15 (act s 7 2)) ≤ act s 15 (act s 1 4) := by
  have h9 : 9 ≤ s := by omega
  have l := low h9
  have mu := valueMu h
  have a14 : act s 14 1 = 4 := by
    simpa only [l.j13_0, l.j1_0, l.j13_1] using next h9 13 0 (by decide)
  have b14 : act s 14 16 = act s 7 2 := by
    simpa only [value13two h, l.j1_2, (lowChain h9).2] using next h9 13 2 (by decide)
  have a15 : act s 15 4 ≤ act s 7 2 := by
    have e := next h9 14 1 (by decide)
    rw [a14,l.j1_1] at e
    rw [e,← b14]
    exact act_mono (by decide)
  have b15 : act s 1 4 ≤ act s 15 16 := by
    have e := next h9 14 4 (by decide)
    rw [delta h] at e
    rw [e]
    exact act_ge (act_le ..) _
  have a8 : act s 8 4 = act s 7 2 := by
    simpa only [l.j7_1,l.j1_1] using next h9 7 1 (by decide)
  have b8 : act s 8 (act s 7 2) = act s 7 4 := by
    simpa only [l.j1_2] using next h9 7 2 (by decide)
  have a7 : act s 7 4 ≤ act s 1 4 := by
    rw [← (links h9).1]
    exact Nat.le_trans (atSeven h9) (act_mono (by decide))
  let X := table s 15 8
  have fx : Fix s X 2 := by
    apply Boost.fixed
    rw [show v s 8 = 3 from v_pow (by omega : 3 ≤ s)]
    exact Nat.le_trans (by decide : 2 ≤ 3) (act_ge (by omega) _)
  have left : act s 15 (act s 7 2) ≤ act s X (act s 7 2) :=
    calc
      _ = act s X (act s 15 4) := by rw [show X = _ from rfl,act_intertwine,a8]
      _ ≤ _ := act_mono a15
  have right : act s X (act s 7 4) ≤ act s 15 (act s 1 4) :=
    calc
      _ ≤ act s X (act s 15 16) := act_mono (Nat.le_trans a7 b15)
      _ = act s 15 (act s 8 16) := act_intertwine ..
      _ ≤ act s 15 (act s 8 (act s 7 2)) := act_mono (act_mono (by omega))
      _ ≤ _ := by rw [b8]; exact act_mono a7
  exact Nat.le_trans (Boost.mono left 4)
    (Nat.le_trans (Boost.four h X fx (Nat.lt_of_le_of_lt right cap)) right)

private theorem powersInflate (x : Nat) : x ≤ x^x := by
  by_cases z : x = 0
  · exact Nat.le_trans (Nat.le_of_eq z) (Nat.zero_le _)
  exact Nat.le_trans (Nat.le_of_eq (Nat.pow_one x).symm)
    (Nat.pow_le_pow_right (by omega) (by omega))

private theorem costPowers {k r : Nat} (hr : 16 ≤ r) (hk : k ≤ r+1) :
    (5*(5*2^k))^(5*(5*2^k)) ≤ powers 4 r := by
  have coeff : 50 ≤ 2^r := Nat.le_trans (by decide : 50 ≤ 2^6)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have u : 5*(5*2^k) ≤ powers 1 r :=
    calc
      _ ≤ 5*(5*2^(r+1)) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk))
      _ = 50*2^r := by rw [Nat.pow_succ]; omega
      _ ≤ 2^r*2^r := Nat.mul_le_mul_right _ coeff
      _ = 4^r := (Nat.mul_pow 2 2 r).symm
      _ ≤ r^r := Nat.pow_le_pow_left (by omega) _
      _ = _ := rfl
  calc
    _ ≤ powers 2 r := Boost.mono u 1
    _ ≤ powers 3 r := powersInflate _
    _ ≤ powers 4 r := powersInflate _

/-- Bound the cost at width 5·2^k. Only visibility of R15 is required. -/
theorem timeBound {s k : Nat} (h : 17 ≤ s) (cap : act s 15 (act s 1 4) < s)
    (hk : k ≤ act s 15 (act s 7 2) + 1) :
    (5*(5*2^k))^(5*(5*2^k)) ≤ act s 15 (act s 1 4) := by
  have m := valueMu h
  have r : 16 ≤ act s 15 (act s 7 2) :=
    Nat.le_trans (by omega : 16 ≤ act s 7 2) (act_ge (act_le ..) _)
  exact Nat.le_trans (costPowers r hk) (timePowers h cap)

end Fib16
