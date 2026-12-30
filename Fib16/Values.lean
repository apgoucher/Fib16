import Fib16.Tables.Delta
import Fib16.Tables.Eleven
import Fib16.Tables.Restart

/-! Low readings and digit calculations used by the Fibonacci proof. -/
set_option autoImplicit false
namespace Fib16
open Laver Astra Astra.Table

private theorem smallEntry {k a b y : Nat} (hk : k ≤ 9) (ha : a < 512)
    (h : Small.lookup a b % 2^k = y) : table k a b = y := by
  rw [← project hk, Small.exactLookup _ _ ha]
  exact h

private theorem periodReduce {s a p : Nat} (z : table s a p = 0) (b : Nat) :
    table s a (b%p) = table s a b :=
  Laver.reduce (Nat.mod_lt _ (Nat.two_pow_pos _)) z _

private theorem projectEntry {r s a b y : Nat} (le : r ≤ s)
    (h : table r a b = y) : C s r (table s a b) y := by
  unfold C
  rw [Nat.min_eq_right le, project le, ← h, Nat.mod_eq_of_lt (table_lt ..)]

theorem twoThree {s : Nat} (h : 17 ≤ s) : C s 8 (table s 2 3) 15 :=
  projectEntry (by omega) (smallEntry (by decide) (by decide) (by decide +kernel))

theorem value13two {s : Nat} (h : 17 ≤ s) : act s 13 2 = 16 := by
  have h9 : 9 ≤ s := by omega
  have e := next h9 13 1 (by decide)
  rw [(low h9).j13_1, (low h9).j1_1, Astra.delta h] at e
  exact e.symm

theorem valueMu {s : Nat} (h : 17 ≤ s) : 17 ≤ act s 7 2 := by
  have p := act_strict (s:=s) (a:=13) (u:=2) (by rw [value13two h]; omega)
    (by decide : 2 < 4)
  rw [value13two h, (Astra.lowChain (by omega : 9 ≤ s)).2] at p
  exact p

/-- Apply the row restart calculation at cutoff 17 using only visible low readings. -/
theorem oneTwo17 : table 17 1 2 = 12 := by
  have h : 9 ≤ 17 := by decide
  have l := low h
  have m := valueMu (s:=17) (by decide)
  have e8 : act 17 8 4 = act 17 7 2 := by
    simpa only [l.j7_1,l.j1_1] using next h 7 1 (by decide)
  have e9 : act 17 9 2 = act 17 7 2 := by
    simpa only [l.j8_2,l.j1_2,e8] using next h 8 2 (by decide)
  have e10 : act 17 10 2 = act 17 7 2 := by
    simpa only [l.j9_1,l.j1_1,e9] using next h 9 1 (by decide)
  have e11 := (Astra.lowChain h).1
  have ge (a : Nat) (ha : act 17 a 2 = act 17 7 2) : 17 ≤ act 17 a 3 :=
    Nat.le_trans (by rwa [ha]) (act_mono (by decide : 2 ≤ 3))
  have g6 := ge 7 rfl
  rw [(Astra.links h).2.2] at g6
  have g5 : 17 ≤ act 17 6 3 := Nat.le_trans g6 (act_mono (by decide))
  rw [(Astra.links h).2.1] at g5
  exact Astra.Sharp.twelve (Nat.le_refl _) (by decide) g5 g6 m
    (ge 9 e9) (ge 10 e10) (ge 11 e11)

theorem jTwo {s : Nat} (h : 17 ≤ s) : C s 17 (table s 1 2) 12 :=
  projectEntry h oneTwo17

theorem oneThree16 : table 16 1 3 = 14 := by
  have t : table 16 1 2 = 12 := by
    rw [← project (by decide : 16 ≤ 17), oneTwo17]
  have p : table 16 13 4 = 0 := by
    apply (zero_iff ..).mpr
    exact (v_table (by decide : 16 ≤ 17) 13 (2^2)).mp
      (Nat.le_of_eq (value13two (s:=17) (by decide)).symm)
  have q : table 16 13 13 = 14 := by
    rw [← periodReduce p 13,show 13%4=1 by decide,table_one]
  have e := table_step 16 1 2
  have f := table_step 16 12 1
  rw [table_one,show (12+1)%2^16=13 by decide] at f
  rw [t] at e
  exact e.trans (f.trans q)

theorem jThree {s : Nat} (h : 17 ≤ s) : C s 16 (table s 1 3) 14 :=
  projectEntry (by omega) oneThree16

theorem oneFive11 : table 11 1 5 = 242 := by
  have t : table 11 1 3 = 14 := by
    rw [← project (by decide : 11 ≤ 16), oneThree16]
  have m : table 11 15 15 = 240 := by
    rw [← project (by decide : 11 ≤ 17), Astra.fifteen15]
  have e : table 11 14 2 = 240 := by
    have p := table_step 11 14 1
    rw [table_one,show (14+1)%2^11=15 by decide] at p
    exact p.trans m
  have f : table 11 1 4 = 240 := by
    have p := table_step 11 1 3
    rw [t] at p
    exact p.trans e
  have g := table_step 11 1 4
  rw [f] at g
  exact g.trans (Astra.add240 2 (by decide) (by decide))

theorem row242 : table 11 242 8 = 1024 := Astra.row242

/-- The calculation at order eleven persists at every higher order. -/
theorem oneFiveThree {s : Nat} (h : 11 ≤ s) : act s (table s 1 5) 3 = 10 := by
  have p := act_clip h 242 3
  have a : act 11 242 3 = 10 := by
    change v 11 (table 11 242 8) = 10
    rw [row242]
    exact v_pow (by decide : 10 ≤ 11)
  rw [a] at p
  have e : act s 242 3 = 10 := by omega
  exact (((projectEntry h oneFive11).symm.read (by rw [e]; decide)).symm).trans e

theorem firstFifth {s : Nat} (h : 17 ≤ s) : act s (table s 1 5) 3 = 10 :=
  oneFiveThree (by omega)

private theorem exactMid17 {a b : Nat} (e : v 17 (table 17 a b) = 16) :
    table 17 a b = 65536 := by
  have lt := table_lt 17 a b
  have nz := (v_ne lt).mp (by rw [e]; decide)
  have dv := (le_v (by decide : 16 ≤ 17) _).mp (Nat.le_of_eq e.symm)
  rw [show 2^17=2^16*2 by decide] at lt
  exact (residue_twice lt (Nat.mod_eq_zero_of_dvd dv)).resolve_left nz

theorem value15eight {s : Nat} (h : 17 ≤ s) : act s 15 8 = 16 := by
  have h9 : 9 ≤ s := by omega
  have c := act_clip h9 14 2
  rw [act,Small.exactLookup _ _ (by decide),
    show v 9 (Small.lookup 14 (2^2)) = 8 by decide +kernel] at c
  have d : act s 14 2 = 8 := by omega
  have e := next h9 14 2 (by decide)
  rw [d,(low h9).j1_2,Astra.delta h] at e
  exact e

theorem row15at17 : table 17 15 256 = 65536 :=
  exactMid17 (value15eight (s:=17) (by decide))

theorem oneThree17 : table 17 1 3 = 65550 := by
  have e := value13two (s:=17) (by decide)
  have a : table 17 13 4 = 65536 := exactMid17 e
  have g : 17 ≤ act 17 13 3 := by
    have u := act_strict (s:=17) (a:=13) (u:=2) (by rw [e]; decide) (by decide : 2 < 3)
    rw [e] at u
    exact u
  have p : table 17 13 8 = 0 :=
    (zero_iff ..).mpr ((v_table (Nat.le_refl 17) 13 (2^3)).mp g)
  have c : table 17 65536 14 = 65550 := by
    have low := project (by decide : 16 ≤ 17) 65536 14
    rw [← table_mod_left 16 65536,show 65536%2^16 = 0 by decide,table_zero,
      show 14%2^16 = 14 by decide] at low
    have lt := table_lt 17 65536 14
    have rise := table_rise (by decide : 65536 < 2^17) 14
    rw [show 2^17=131072 by decide] at lt
    rw [show 2^16=65536 by decide] at low
    omega
  have d : table 17 13 13 = 65550 := by
    rw [← periodReduce p 13,show 13%8=4+1 by decide,table_step,a]
    exact c
  have f := table_step 17 12 1
  rw [table_one,show (12+1)%2^17=13 by decide] at f
  have t := table_step 17 1 2
  rw [oneTwo17] at t
  exact t.trans (f.trans d)

/-- Products of the five fifteens, six nines and seven readouts at order seven.
Each equality checks a projected order-nine value. -/
theorem fixedWord7 :
    table 7 15 15 = 112 ∧ table 7 112 15 = 127 ∧ table 7 127 15 = 0 ∧
    table 7 0 15 = 15 ∧ table 7 15 9 = 16 ∧ table 7 16 9 = 25 ∧
    table 7 25 9 = 26 ∧ table 7 26 9 = 27 ∧ table 7 27 9 = 28 ∧
    table 7 28 9 = 93 ∧ table 7 15 4 = 64 ∧ table 7 16 4 = 20 ∧
    table 7 25 2 = 124 ∧ table 7 26 2 = 124 ∧ table 7 27 2 = 96 ∧
    table 7 28 4 = 32 ∧ table 7 93 2 = 96 := by
  repeat' apply And.intro
  all_goals exact smallEntry (by decide) (by decide) (by decide +kernel)

private theorem lookupRead {s a i y : Nat} (h : 9 ≤ s) (ha : a < 512)
    (hy : y < 9) (e : v 9 (Small.lookup a (2^i)) = y) : act s a i = y := by
  have c := act_clip h a i
  rw [act, Small.exactLookup _ _ ha, e] at c
  omega

/-- The remaining entries of the small grid in Appendix C of Paper/Fib16.tex
supplement the fields of Astra.Table.Low. -/
theorem extraReadings {s : Nat} (h : 9 ≤ s) :
    act s 2 3 = 6 ∧ act s 4 3 = 4 ∧ act s 8 1 = 1 ∧ act s 9 0 = 1 ∧
    act s 14 2 = 8 ∧ act s 15 0 = 4 ∧ act s 15 1 = 5 ∧ act s 15 2 = 6 ∧
    act s 15 3 = 7 ∧ act s 15 4 = 8 := by
  repeat' apply And.intro
  all_goals exact lookupRead h (by decide) (by decide) (by decide +kernel)

end Fib16
