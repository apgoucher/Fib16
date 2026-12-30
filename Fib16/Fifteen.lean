import Fib16.Tables.Delta
import Fib16.Tables.Representatives

/-! A clear binary digit excludes representatives with a low reading.
See Appendix D of Paper/Fib16.tex for the digit test and its application. -/

set_option autoImplicit false

namespace Fib16
open Laver Astra Astra.Table Astra.Sharp

/-- A visible action carries an absent bit to an absent bit. -/
theorem transportClear {s P D t : Nat}
    (hd : D % 2^(t+1) < 2^t) (hp : act s P t < s) :
    table s P D % 2^(act s P t + 1) < 2^act s P t := by
  let h := act s P t
  let d := D % 2^(t+1)
  have ts : t+1 ≤ s := visible_input hp
  have hs : h+1 ≤ s := hp
  have cd : C s (t+1) D d := by
    unfold C
    dsimp only [d]
    rw [Nat.min_eq_right ts, Nat.mod_mod]
  have ce : C s (h+1) (table s P D) (table s P d) :=
    (cd.transport P).lower (act_strict hp (Nat.lt_succ_self t))
  unfold C at ce
  rw [Nat.min_eq_right hs, project hs P d] at ce
  have e : v (h+1) (table (h+1) P (2^t)) = h := by
    change act (h+1) P t = h
    rw [act_clip hs, Nat.min_eq_right (Nat.le_succ h)]
  have nz := (v_ne (table_lt ..)).mp (Nat.lt_of_le_of_lt (Nat.le_of_eq e) (Nat.lt_succ_self h))
  have dv := (le_v (Nat.le_succ h) _).mp (Nat.le_of_eq e.symm)
  have lim := table_lt (h+1) P (2^t)
  rw [Nat.pow_succ] at lim
  have top := (residue_twice lim (Nat.mod_eq_zero_of_dvd dv)).resolve_left nz
  have per : 2^t < rowPeriod (h+1) P := by
    obtain ⟨r, _, hr⟩ := rowPeriod_power (h+1) P
    have tr : t < r := by
      apply Nat.lt_of_not_ge
      intro rt
      apply nz
      rw [zero_iff, hr]
      exact Nat.pow_dvd_pow 2 rt
    rw [hr]
    exact Nat.pow_lt_pow_right (by decide) tr
  have lt : d < 2^t := hd
  have rise : table (h+1) P d + (2^t-d) ≤ table (h+1) P (d+(2^t-d)) :=
    rise_block (i := d) (Nat.mod_lt P (Nat.two_pow_pos (h+1))) _ (fun i _ _ =>
      (period_spec (h+1) P).before _ (by omega) (by omega))
  rw [Nat.add_sub_cancel' (Nat.le_of_lt lt), top] at rise
  rw [ce]
  change table (h+1) P d < 2^h
  omega

/-- The binary digits forced by a representative end before any clear bit. -/
theorem repClear {s Q z k h : Nat}
    (bit : Q % 2^(h+1) < 2^h) (hy : act s Q z < s) (hi : h < act s Q z)
    (rep : Rep s Q z k) : h < k := by
  apply Nat.lt_of_not_ge
  intro kh
  obtain ⟨D, he, hd⟩ := rep
  have eq : act s D z = k := by
    by_cases lt : act s D z < k
    · have := he.read lt
      omega
    omega
  have forced := bitfill eq (Nat.lt_of_le_of_lt kh hi) rfl hy he.symm
  let y := act s Q z
  let r := 2^y - Q % 2^y
  have ry := Nat.mod_lt Q (Nat.two_pow_pos y)
  have req : Q % 2^y + r = 2^y := Nat.add_sub_of_le (Nat.le_of_lt ry)
  have rpos : 0 < r := Nat.sub_pos_of_lt ry
  have rmax : r ≤ 2^h := by
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) kh)
    change 2^y - 2^k ≤ Q % 2^y at forced
    dsimp only [r]
    omega
  have dv : 2^(h+1) ∣ 2^y := Nat.pow_dvd_pow 2 hi
  have small : Q % 2^(h+1) + r < 2^(h+1) := by
    have e := Nat.pow_succ 2 h
    omega
  have u := congrArg (· % 2^(h+1)) req
  rw [← Nat.mod_add_mod, Nat.mod_mod_of_dvd Q dv, Nat.mod_eq_of_lt small,
      Nat.mod_eq_zero_of_dvd dv] at u
  omega

private theorem fifteenEight {s : Nat} (hs : 17 ≤ s) : act s 15 8 = 16 := by
  have a : act s 14 2 = 8 := by
    have r := act_clip (show 9 ≤ s by omega) 14 2
    have c : act 9 14 2 = 8 := by
      unfold act
      rw [Small.exactLookup _ _ (by decide)]
      decide +kernel
    omega
  have r := next (show 9 ≤ s by omega) 14 2 (by decide)
  rw [a, (low (by omega : 9 ≤ s)).j1_2, Astra.delta hs] at r
  exact r

/-- The representative test in the adjacent-input comparison. -/
theorem repFifteen {s W k : Nat} (hW : act s W 16 < s)
    (h : Rep s (table s W 15) (act s W 8) k) : act s W 15 < k := by
  have hs : 17 ≤ s := visible_input hW
  have lt := strictAt W (by decide : 15 < 16) hW
  have bit := transportClear (D := 15) (by decide) (Nat.lt_trans lt hW)
  have rd : act s (table s W 15) (act s W 8) = act s W 16 := by
    rw [act_intertwine, fifteenEight hs]
  exact repClear bit (by rw [rd]; exact hW) (by rw [rd]; exact lt) h

end Fib16
