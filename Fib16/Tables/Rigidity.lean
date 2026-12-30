import Fib16.Tables.Growth

/-!
# Reading missing bits from short intervals

The underlying growth argument is due to Dougherty. We use the
missing-bit observation from the DyadicBasics and IndexRigidity
calculations in Laver Table Results. Here the length-four case uses
three explicit intervals, read from columns 1, 3 and 7.
-/
set_option autoImplicit false
namespace Astra
open Laver Astra.Table

variable {s a x : Nat}

/-- The digit of a row at any visible image of its action is zero. -/
theorem clearBit (h : act s a x < s) :
    a % 2^(act s a x+1) < 2^act s a x := by
  let y := table s a (2^x)
  let r := act s a x
  have hr : r + 1 ≤ s := h
  have atR : y % 2^r = 0 := Nat.mod_eq_zero_of_dvd
    ((le_v (Nat.le_of_lt h) y).mp (Nat.le_refl _))
  have above : y % 2^(r+1) ≠ 0 := by
    intro eq
    have impossible : r + 1 ≤ r := (le_v hr y).mpr (Nat.dvd_of_mod_eq_zero eq)
    exact Nat.not_succ_le_self r impossible
  have middle : y % 2^(r+1) = 2^r := by
    have bound := Nat.mod_lt y (Nat.two_pow_pos (r+1))
    rw [Nat.pow_succ] at bound
    have mult : y % 2^(r+1) % 2^r = 0 := by
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ r)), atR]
    exact (residue_twice bound mult).resolve_left above
  have grow := op_rise (Nat.mod_lt a (Nat.two_pow_pos (r+1))) (2^x)
  change table (r+1) a (2^x) = 0 ∨ a % 2^(r+1) < table (r+1) a (2^x) at grow
  rw [← project hr] at grow
  exact Nat.lt_of_lt_of_eq (grow.resolve_left above) middle

/-- An interval of images starting at b and ending at b+n has no room
for a set digit. Remove the highest digit and recurse on the shorter interval. -/
private theorem packed {b n : Nat} (start : b ≤ act s a 0)
    (stop : act s a n ≤ b+n) (room : b+n < s) :
    a % 2^(b+n+1) < 2^b := by
  induction n with
  | zero =>
    rw [Nat.add_zero] at stop room ⊢
    have eq := Nat.le_antisymm stop start
    exact eq ▸ clearBit (Nat.lt_of_le_of_lt stop room)
  | succ n ih =>
    have vis := Nat.lt_of_le_of_lt stop room
    have span := distance (Nat.zero_le _) vis
    have eq : act s a (n+1) = b+(n+1) := by omega
    have bit := clearBit vis
    rw [eq] at bit
    have prev := strictAt a (by omega : n < n+1) vis
    have smaller := ih (by omega) (by omega)
    have trunc := Nat.mod_mod_of_dvd a (Nat.pow_dvd_pow 2 (Nat.le_succ (b+(n+1))))
    rw [Nat.mod_eq_of_lt bit] at trunc
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq trunc) smaller

theorem consecutive (h : act 17 a 8 < 17) (lo : 8 ≤ act 17 a 0) :
    a % 2^17 < 256 :=
  packed (n := 8) lo (by omega) (by decide)

/-- At the ends of a jump of four, the row in column 2^i−1 sends
0 and 4 to those ends. Its residue bounds the original row from above. -/
private theorem jumpFour {i b : Nat}
    (e : act 17 a 0 = 0) (f : act 17 a 1 = 4)
    (u : act 17 a i = b) (w : act 17 a (i+1) = b+4)
    (pos : 0 < b) (cap : b+4 < 17) : a % 2^(b+5) < 2^b := by
  let c := table 17 a (2^i-1)
  have fit : i+1 ≤ 17 := Nat.le_of_lt (visible_input (a := a) (x := i+1) (by omega))
  have start : act 17 c 0 = b := by
    unfold c
    rw [← e, act_intertwine, adjacent_zero (by omega), u]
  have stop : act 17 c 4 = b+4 := by
    unfold c
    rw [← f, act_intertwine, adjacent_one fit, w, f]
  have bound : c % 2^(b+5) < 2^b := packed (Nat.le_of_eq start.symm) (Nat.le_of_eq stop) cap
  have nz : c % 2^(b+5) ≠ 0 := by
    intro z
    have large : b+5 ≤ v 17 c := (le_v (by omega) c).mpr (Nat.dvd_of_mod_eq_zero z)
    have fixed := act_fix_below 17 c 0 (by omega)
    omega
  have grow : c % 2^(b+5) = 0 ∨ a % 2^(b+5) < c % 2^(b+5) := by
    unfold c
    rw [project (by omega : b+5 ≤ 17)]
    exact op_rise (Nat.mod_lt a (Nat.two_pow_pos _)) _
  exact Nat.lt_trans (grow.resolve_left nz) bound

theorem tight (h : act 17 a 4 < 17) (e : act 17 a 0 = 0) (lo : 4 ≤ act 17 a 1) :
    a % 2^17 < 16 := by
  have endGap := repeat_gap (i := 3) h
  have midGap := repeat_gap (i := 2) (Nat.lt_of_le_of_lt
    (act_mono (by decide : 2+1 ≤ 4)) h)
  have firstGap := repeat_gap (i := 1) (Nat.lt_of_le_of_lt
    (act_mono (by decide : 1+1 ≤ 4)) h)
  simp only [Nat.reduceAdd] at firstGap midGap endGap
  have first : act 17 a 1 = 4 := by omega
  have second : act 17 a 2 = 8 := by omega
  have third : act 17 a 3 = 12 := by omega
  have fourth : act 17 a 4 = 16 := by omega
  have hi := jumpFour (i := 3) e first third fourth (by decide) (by decide)
  have mid := jumpFour (i := 2) e first second third (by decide) (by decide)
  have bot := jumpFour (i := 1) e first first second (by decide) (by decide)
  omega

end Astra
