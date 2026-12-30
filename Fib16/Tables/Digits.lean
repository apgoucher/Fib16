import Fib16.Tables.Readings
import Fib16.Tables.Rigidity

/-!
# Periods between multiples of 16 and 256

Use the two digit positions from the finite scaling argument of
AstraMath (following hzyhhzy and Dougherty). In each position, prove
a statement about a range of residues by descending through the range.
A small certificate selects one of two columns for every residue.
All its inputs are certified at order 9.
-/
set_option autoImplicit false

namespace Astra
open Laver Astra.Table

private theorem project9 {m x : Nat} (hm : m ≤ 9) (y : Nat) :
    table 17 x y % 2^m = Small.lookup (x % 2^m) y % 2^m := by
  have lim : 2^m ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  rw [← Small.exactLookup _ _ (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) lim),
      project (by omega : m ≤ 17), project hm, table_mod_left]

private theorem image {a i u : Nat} (lt : u < 9) (ha : a < 512)
    (eq : v 9 (Small.lookup a (2^i)) = u) : act 17 a i = u := by
  have h := act_clip (by decide : 9 ≤ 17) a i
  rw [act, Small.exactLookup _ _ ha, eq] at h
  omega

private theorem positive {x b : Nat} (h : table 17 x b % 65536 ≠ 0) :
    x % 65536 < table 17 x b % 65536 := by
  rw [project (by decide : 16 ≤ 17), ← table_mod_left] at h ⊢
  exact (table_rise (Nat.mod_lt _ (Nat.two_pow_pos _)) _).resolve_left h

private theorem pull {a b i n t : Nat} (ib : act 17 b i = n)
    (atLeast : t ≤ act 17 a i) (full : act 17 (table 17 a b) t = 17) :
    act 17 a n = 17 := by
  have h := act_mono (s := 17) (a := table 17 a b) atLeast
  rw [act_intertwine, ib, full] at h
  exact Nat.le_antisymm (act_le ..) h

/-- Columns 1 and 4 each send a known point to 4. The new row
must be aligned and still leave room for the digit's trailing ones. -/
private def good (m r top pad b i : Nat) : Bool :=
  let z := Small.lookup r b % 2^m
  Small.lookup r (2^i) % 2^m == 0 &&
    r < z && z + pad ≤ top && z % (pad+1) == 0

private theorem advance {x m top pad : Nat} (hm : m ≤ 9)
    (test : (good m (x%2^m) top pad 1 2 || good m (x%2^m) top pad 4 3) = true)
    (step : ∀ z, x%65536 < z%65536 → x%2^m < z%2^m →
      z%2^m + pad ≤ top → z%2^m % (pad+1) = 0 → act 17 z m = 17) :
    act 17 x 4 = 17 := by
  have useColumn (b i : Nat) (ib : act 17 b i = 4)
      (h : good m (x%2^m) top pad b i = true) : act 17 x 4 = 17 := by
    simp only [good, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rw [← project9 hm, ← project9 hm] at h
    obtain ⟨⟨⟨zero, inc⟩, cap⟩, align⟩ := h
    apply pull ib ((le_v (show m ≤ 17 by omega) _).mpr (Nat.dvd_of_mod_eq_zero zero))
    refine step _ (positive ?_) inc cap align
    intro z
    have dv : 2^m ∣ 65536 := Nat.pow_dvd_pow 2 (show m ≤ 16 by omega)
    rw [← Nat.mod_mod_of_dvd (table 17 x b) dv, z, Nat.zero_mod] at inc
    omega
  rcases Bool.or_eq_true .. |>.mp test with h|h
  · exact useColumn 1 2 (low (by decide : 9 ≤ 17)).j1_2 h
  · exact useColumn 4 3 (image (by decide) (by decide) (by decide +kernel)) h

private theorem choices :
    (List.range 13).all (fun j =>
      let i := j+1
      (good 4 i 14 0 1 2 || good 4 i 14 0 4 3) &&
      (good 8 (16*i+15) 239 15 1 2 || good 8 (16*i+15) 239 15 4 3)) := by
  decide +kernel

private theorem pick (i : Nat) (lo : 0 < i) (hi : i < 14) :
    (good 4 i 14 0 1 2 || good 4 i 14 0 4 3) = true ∧
    (good 8 (16*i+15) 239 15 1 2 || good 8 (16*i+15) 239 15 4 3) = true := by
  have h := List.all_eq_true.mp choices (i-1) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel lo, Bool.and_eq_true] using h

theorem digitSmall {x : Nat} (large : 16 ≤ x % 65536) (lo : 0 < x % 16)
    (hi : x % 16 < 15) : act 17 x 4 = 17 := by
  by_cases endRow : x % 16 = 14
  · have even : act 17 x 0 = 0 := by
      have h := le_v (by decide : 1 ≤ 17) (x+1)
      rw [act, Nat.pow_zero, table_one, v_mod]
      omega
    have big : 4 ≤ act 17 x 1 := by
      rw [act, le_v (by decide), Nat.dvd_iff_mod_eq_zero, project9 (by decide : 4 ≤ 9), endRow]
      decide +kernel
    have := act_le 17 x 4
    exact Nat.le_antisymm this (Nat.le_of_not_lt (fun lt => by have := tight lt even big; omega))
  apply advance (by decide : 4 ≤ 9) (pick (x%16) lo (by omega)).1
  intro z larger h lim _
  exact digitSmall (x := z) (by omega) (by omega) (by omega)
termination_by 15 - x%16
decreasing_by omega

theorem addFifteen {x : Nat} (large : 16 ≤ x % 65536) (dvd : 16 ∣ x) :
    table 17 x 15 = (x+15) % 131072 := by
  suffices ∀ j < 15, table 17 x (j+1) = (x+j+1) % 131072 by
    have h := this 14 (by decide)
    rwa [Nat.add_assoc] at h
  intro j
  induction j with
  | zero => intro; exact table_one ..
  | succ j ih =>
    intro hj
    have d := digitSmall (x:=x+j+1) (by omega) (by omega) (by omega)
    have per := (v_table (Nat.le_refl 17) _ _).mp (Nat.le_of_eq d.symm)
    have e := (shift_iff ..).mpr (Nat.dvd_trans per dvd) 1 (by decide)
    rw [table_step, ih (by omega), table_mod_left, Nat.add_comm x 1, e, table_one]
    rfl

private theorem lift15 {x n : Nat} (large : 16 ≤ x % 65536) (dvd : 16 ∣ x)
    (h : n ≤ act 17 x 4) (p : act 17 (x+15) n = 17) : act 17 x 8 = 17 := by
  apply pull (b := 15) (image (by decide) (by decide) (by decide +kernel)) h
  rw [act, addFifteen large dvd, table_mod_left]
  exact p

private theorem digitEnd {x : Nat} (large : 16 ≤ x % 65536)
    (lo : 15 < x % 256) (hi : x % 256 < 240) (last : x % 16 = 15) :
    act 17 x 4 = 17 := by
  by_cases endRow : x % 256 = 239
  · have first : act 17 x 0 = 4 := by
      have h := le_v (by decide : 4 ≤ 17) (x+1)
      have g := le_v (by decide : 5 ≤ 17) (x+1)
      rw [act, Nat.pow_zero, table_one, v_mod]
      omega
    have second : 8 ≤ act 17 x 1 := by
      rw [act, le_v (by decide), Nat.dvd_iff_mod_eq_zero, project9 (by decide : 8 ≤ 9), endRow]
      decide +kernel
    have gap (k : Nat) (lt : act 17 x (k+1) < 17) :
        act 17 x k + 4 ≤ act 17 x (k+1) := by have := repeat_gap lt; omega
    refine Nat.le_antisymm (act_le ..) (Nat.le_of_not_lt (fun lt => ?_))
    have h3 := strictAt x (by decide : 3 < 4) lt
    have h2 := strictAt x (by decide : 2 < 4) lt
    have a : act 17 x 1 + 4 ≤ act 17 x 2 := gap 1 (Nat.lt_trans h2 lt)
    have b : act 17 x 2 + 4 ≤ act 17 x 3 := gap 2 (Nat.lt_trans h3 lt)
    have c : act 17 x 3 + 4 ≤ act 17 x 4 := gap 3 lt
    omega
  have chk := (pick (x%256/16) (by omega) (by omega)).2
  rw [show 16*(x%256/16)+15 = x%256 by omega] at chk
  apply advance (by decide : 8 ≤ 9) chk
  intro z larger h lim dvd
  refine lift15 (by omega) (by omega) (act_ge (by decide : 4 ≤ 17) _) ?_
  exact digitEnd (by omega) (by omega) (by omega) (by omega)
termination_by 240 - x%256
decreasing_by omega

theorem digitFour {x : Nat} (large : 16 ≤ x % 65536) (nz : 0 < x % 16)
    (bound : x % 256 < 240) (edge : x % 256 ≠ 15) : act 17 x 4 = 17 := by
  by_cases h : x % 16 = 15
  · exact digitEnd large (by omega) bound h
  exact digitSmall large nz (by omega)

private theorem topRow {x : Nat} (large : 256 ≤ x % 65536) (h : x % 256 = 255) :
    act 17 x 8 = 17 := by
  have e : 8 ≤ act 17 x 0 := by
    rw [act, Nat.pow_zero, table_one, v_mod, le_v (by decide)]
    omega
  exact Nat.le_antisymm (act_le ..) (Nat.le_of_not_lt (fun lt => by have := consecutive lt e; omega))

private theorem toEight {x : Nat} (h : x % 256 = 15 ∨ x % 256 = 240) :
    8 ≤ act 17 x 4 := by
  rw [act, le_v (by decide), Nat.dvd_iff_mod_eq_zero, project9 (by decide : 8 ≤ 9)]
  rcases h with h|h <;> rw [h] <;> decide +kernel

private theorem aligned {x : Nat} (large : 256 ≤ x % 65536)
    (lo : 0 < x % 256) (dvd : 16 ∣ x) : act 17 x 8 = 17 := by
  by_cases h : x % 256 = 240
  · exact lift15 (by omega) dvd (toEight (.inr h)) (topRow (by omega) (by omega))
  exact lift15 (by omega) dvd (act_ge (by decide : 4 ≤ 17) _)
    (digitEnd (by omega) (by omega) (by omega) (by omega))

/-- A nonzero low byte above the first block forces a period dividing 256. -/
theorem digitEight {x : Nat} (large : 256 ≤ x % 65536) (nz : 0 < x % 256) :
    act 17 x 8 = 17 := by
  by_cases m : 16 ∣ x
  · exact aligned large nz m
  by_cases last : x % 256 = 255
  · exact topRow large last
  by_cases edge : x % 256 = 15
  · have r : table 17 x 15 % 256 = 240 := by
      rw [project9 (by decide : 8 ≤ 9), edge]
      decide +kernel
    have := positive (x:=x) (b:=15) (by omega)
    apply pull (b := 15) (image (by decide) (by decide) (by decide +kernel)) (toEight (.inl edge))
    exact aligned (by omega) (by omega) (by omega)
  have h : act 17 x 4 = 17 := by
    by_cases e : x % 16 = 15
    · exact digitEnd (by omega) (by omega) (by omega) e
    exact digitSmall (by omega) (by omega) (by omega)
  have := act_mono (s:=17) (a:=x) (by decide : 4 ≤ 8)
  exact Nat.le_antisymm (act_le ..) (by omega)

end Astra
