import Fib16.Tables.Congruence

/-!
# Growth of visible finite actions

This develops the adjacent-row and dilation arguments used in Beren's
Rush16 and the AstraMath audit. The additive interval is hzyhhzy's
EndpointMidpoint argument, using the period bound for finite tables.
For the growth estimates we use Dougherty's method of transporting
a gap between consecutive inputs along application.
-/

set_option autoImplicit false
namespace Astra.Table
open Laver

variable {s m i a b x y A Y : Nat}

theorem period_room (ha : a < 2^s) : a + rowPeriod s a ≤ 2^s := by
  apply (Fib16.tables s).period_bound ha
  have c := period_spec s a
  refine ⟨c.pos, (table_mul s a _).symm.trans c.at_p, ?_⟩
  intro k hk kp z
  exact c.before k hk kp ((table_mul s a k).trans z)

/-- A positive row less than one block below the old endpoint has
period dividing the block size even after the table doubles. -/
private theorem nearEnd (hi : 2^m < a + 2^i) (ha : a < 2^m) :
    rowPeriod (m+1) a ∣ 2^i := by
  have bound := period_room ha
  obtain ⟨k, _, hk⟩ := rowPeriod_power m a
  have headroom : k+1 ≤ i :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have divides := Nat.pow_dvd_pow 2 headroom
  rw [Nat.pow_succ, ← hk] at divides
  apply Nat.dvd_trans _ divides
  rcases rowPeriod_double m a with same | twice
  · rw [same]
    exact Nat.dvd_mul_right _ _
  · rw [twice]
    exact Nat.dvd_refl _

/-- For the aligned row, column one and subsequent positive columns
are consecutive up to the old endpoint. -/
theorem gap_prefix (him : i < m) (hb : 0 < b) (hb' : b ≤ 2^i) :
    table (m+1) (2^m - 2^i) b = 2^m - 2^i + b := by
  let r := 2^m - 2^i
  have edge : r + 2^i = 2^m :=
    Nat.sub_add_cancel (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt him))
  have cap := Nat.pow_lt_pow_succ (n:=m) (by decide : 1 < 2)
  have align : 2^i ∣ r :=
    Nat.dvd_sub (Nat.pow_dvd_pow 2 (Nat.le_of_lt him)) (Nat.dvd_refl _)
  have ones (y : Nat) (hy : y < 2^m) : table (m+1) y 1 = y+1 :=
    (table_one _ _).trans (Nat.mod_eq_of_lt (by omega))
  change table (m+1) r b = r + b
  induction hb with
  | refl => exact ones r (by omega)
  | @step k pos prev =>
    have kp : 0 < k := pos
    have shift := Nat.dvd_trans
      (nearEnd (a:=r+k) (m:=m) (i:=i) (by omega) (by omega)) align
    have jump := (shift_iff _ _ _).mpr shift 1 (by decide)
    calc
      _ = table (m+1) (r+k) (1+r) := by
        rw [table_step, prev (by omega), Nat.add_comm r 1]
      _ = r + k.succ := jump.trans (ones _ (by omega))

theorem move_pow (hs : i < s) : act s (2^i) i = i+1 := by
  by_cases cap : s = i+1
  · have up := act_moves (s:=s) (a:=2^i) (by rw [v_pow (Nat.le_of_lt hs)]; exact hs)
    rw [v_pow (Nat.le_of_lt hs)] at up
    exact Nat.le_antisymm (cap ▸ act_le s (2^i) i) up
  have lo : i+2 ≤ s := by omega
  have mid := gap_prefix (Nat.lt_succ_self i) (Nat.two_pow_pos i) (Nat.le_refl _)
  have double : 2^(i+1) = 2^i + 2^i := by rw [Nat.pow_succ]; omega
  rw [double, Nat.add_sub_cancel] at mid
  have cut := act_clip lo (2^i) i
  have eq : act (i+2) (2^i) i = i+1 := by
    unfold act
    rw [mid, ← double]
    exact v_pow (Nat.le_succ _)
  omega

theorem adjacent_zero (hs : i ≤ s) : act s (2^i-1) 0 = i := by
  have col : table s (2^i-1) 1 = 2^i % 2^s := by
    rw [table_one, Nat.sub_add_cancel (Nat.two_pow_pos i)]
  exact (congrArg (v s) col).trans ((v_mod s _).trans (v_pow hs))

theorem adjacent_one (hs : i+1 ≤ s) : act s (2^i-1) 1 = i+1 := by
  have first := adjacent_zero (s:=s) (i:=1) (by omega)
  have e := appRead s (2^i-1) 1 0 (adjacent_zero (by omega)) first
  rw [table_one, Nat.sub_add_cancel (Nat.two_pow_pos i),
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hs), move_pow hs] at e
  exact e.symm

theorem adjacent (hi : 0 < i) (hs : i+1 ≤ s) :
    v s (2^i-1) = 0 ∧ act s (2^i-1) 0 = i ∧ act s (2^i-1) 1 = i+1 := by
  have zero := adjacent_zero (s:=s) (i:=i) (by omega)
  refine ⟨Nat.eq_zero_of_not_pos ?_, zero, adjacent_one hs⟩
  intro pos
  exact (Nat.ne_of_gt hi) (zero.symm.trans (act_fix_below _ _ 0 pos))

theorem visible_input (p : act s a x < s) : x < s :=
  Nat.lt_of_not_ge fun bad =>
    (Nat.not_le_of_lt p) (Nat.le_trans (Nat.le_of_eq (act_top s a).symm) (act_mono bad))

/-- Compare an action with a given lower envelope, restricting each
step to the portion where the next output is visible. -/
private theorem compareVisible (f : Nat → Nat) (lo : x ≤ y)
    (start : f x ≤ act s a x)
    (grow : ∀ t, x ≤ t → act s a (t+1) < s → f t ≤ act s a t →
      f (t+1) ≤ act s a (t+1))
    (cap : act s a y < s) : f y ≤ act s a y := by
  induction lo with
  | refl => exact start
  | @step t ht prev =>
    have small := Nat.lt_of_le_of_lt (act_mono (Nat.le_succ t)) cap
    exact grow t ht cap (prev small)

theorem distance (h : x ≤ y) (p : act s a y < s) :
    act s a x + (y-x) ≤ act s a y := by
  apply compareVisible (fun k => act s a x + (k-x)) h (by simp) _ p
  intro t ht cap bound
  have rise := strictAt a (Nat.lt_succ_self t) cap
  exact Nat.le_trans (by rw [Nat.succ_sub ht]; exact Nat.succ_le_succ bound) rise

/-- Transport the first two input indices to consecutive indices i and i+1. -/
private theorem endpoints (a : Nat) (hs : i < s) :
    ∃ B, act s B (act s a 0) = act s a i ∧
         act s B (act s a 1) = act s a (i+1) ∧
         act s a 0 ≤ v s B := by
  refine ⟨table s a (2^i-1),?_,?_,?_⟩
  · exact appRead s a _ 0 rfl (adjacent_zero (Nat.le_of_lt hs))
  · exact appRead s a _ 1 rfl (adjacent_one hs)
  · rw [act_spec]
    exact act_mono (Nat.zero_le _)

theorem repeat_gap (p : act s a (i+1) < s) :
    act s a i + (act s a 1 - act s a 0) ≤ act s a (i+1) := by
  obtain ⟨B, left, right, _⟩ := endpoints a
    (Nat.lt_of_succ_lt (visible_input p))
  have live := Nat.lt_of_le_of_lt (Nat.le_of_eq right) p
  have d := distance (act_mono (Nat.zero_le 1)) live
  rwa [left,right] at d

theorem linear_growth (h0 : act s a 0 = 0) (p : act s a i < s) :
    i * act s a 1 ≤ act s a i := by
  apply compareVisible (fun k => k * act s a 1) (Nat.zero_le i) (by simp) _ p
  intro t _ cap bound
  have inc := repeat_gap cap
  rw [h0, Nat.sub_zero] at inc
  rw [Nat.succ_mul]
  exact Nat.le_trans (Nat.add_le_add bound (Nat.le_refl _)) inc

theorem power_step (h0 : act s Y 0 = 1) (h1 : act s Y 1 = A)
    (p : act s Y (i+1) < s) : A * act s Y i ≤ act s Y (i+1) := by
  obtain ⟨B, left, right, high⟩ := endpoints Y
    (Nat.lt_of_succ_lt (visible_input p))
  rw [h0] at left high
  rw [h1] at right
  have origin := act_fix_below s B 0 high
  have linear := linear_growth origin (Nat.lt_of_le_of_lt (Nat.le_of_eq right) p)
  rwa [left,right] at linear

theorem self_power (h0 : act s Y 0 = 1) (h1 : act s Y 1 = A)
    (p : act s Y i < s) : A^i ≤ act s Y i := by
  apply compareVisible (fun k => A^k) (Nat.zero_le i) (by simp [h0]) _ p
  intro t _ cap bound
  exact Nat.le_trans (Nat.le_of_eq Nat.pow_succ')
    (Nat.le_trans (Nat.mul_le_mul_left A bound) (power_step h0 h1 cap))

end Astra.Table

