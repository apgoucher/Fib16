import Fib16.Machine

/-!
## The launch and packet conversion of 227683

See Appendix B of `Paper/Fib16.tex`. The finite paths use arbitrary exterior streams,
so their equalities also check that the exterior is preserved.
-/

set_option autoImplicit false

namespace Fib16
open Rad
open Tape (U V std)
open Hist (bars word)

theorem setup_zero (n : Nat) :
    setup n 0 = atR qA blank (O (ones n blank)) := by
  simp only [setup, packets, blank_head]

private theorem blankZeros (n : Nat) : zeros n blank = blank := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change O (zeros n blank) = blank
    rw [ih, blank_head]

-- A small list-based evaluator for the fixed segments.
-- Fail if a read or a left move would leave the displayed window.
private def framed : Nat → Fin 16 → List Bool → List Bool →
    Option (Fin 16 × List Bool × List Bool)
  | 0, q, a, b => some (q, a, b)
  | _+1, _, _, [] => none
  | n+1, q, a, y::b =>
    match machine q y with
    | ⟨d, .R, some p⟩ => framed n p (d::a) b
    | ⟨d, .L, some p⟩ => match a with
      | x::u => framed n p u (x::d::b)
      | [] => none
    | _ => none

private def extend (u : List Bool) (s : Side) := u.foldr cons s

private theorem framed_run {n : Nat} {q p : Fin 16} {a b u v : List Bool}
    (e : framed n q a b = some (p,u,v)) (l r : Side) :
    run machine n (atR q (extend a l) (extend b r)) =
      atR p (extend u l) (extend v r) := by
  induction n generalizing q a b with
  | zero =>
    simp only [framed, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    rfl
  | succ n ih =>
    cases b with
    | nil => simp [framed] at e
    | cons y b =>
      rw [framed] at e
      rw [run]
      change run machine n (applyAct (machine q y) (extend a l) (extend b r)) = _
      cases h : machine q y with
      | mk d dir dest =>
        rw [h] at e
        cases dest with
        | none => cases dir <;> contradiction
        | some s =>
          cases dir with
          | R => exact ih (q := s) (a := d::a) (b := b) e
          | L =>
            cases a with
            | nil => contradiction
            | cons x a => exact ih (q := s) (a := a) (b := x::d::b) e

-- Start on cell 0. The framed cells are −11 through 12.
private theorem launchFrame (l r : Side) :
    run machine 399 (atR qC (zeros 11 l) (zeros 13 r)) =
      atR qA l (O (ones 6 (zeros 17 r))) := by
  have e : framed 399 qC (List.replicate 11 false) (List.replicate 13 false) =
      some (qA, [], false :: (List.replicate 6 true ++ List.replicate 17 false)) := by
    decide +kernel
  exact framed_run e l r

theorem blank_to_setup :
    run machine 399 (Rad.start (n := 16) (by decide)) = setup 6 0 := by
  have p := launchFrame blank blank
  simp only [blankZeros] at p
  rw [setup_zero]
  exact p

-- K0 G0 N1 M0 G1 transfers a single mark across the zeros.
private theorem shiftMarks (n : Nat) (l r : Side) :
    run machine (5*n) (atR qK (O l) (O (O (ones n r)))) =
      atR qK (O (ones n l)) (O (O r)) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    have tick : run machine 5 (atR qK (O l) (O (O (ones (n+1) r)))) =
        atR qK (O (I l)) (O (O (ones n r))) := by rfl
    rw [show 5*(n+1) = 5+5*n by omega, run_add, tick, ih]
    unfold ones I
    rw [last_bit]

-- K0 G0 N1 M0 G0 N0 N1 M1 I0 O0 L0 P1 L1
private theorem packetTurn (l r : Side) :
    run machine 13 (atR qK (O (I l)) (O (O (O (O r))))) =
      atL qA l (O (O (O (O (I (I r)))))) := by
  have e : framed 12 qK [false,true] [false,false,false,false] =
      some (qL, [], [true,false,false,false,true,true]) := by
    decide +kernel
  have h : run machine 12 (atR qK (O (I l)) (O (O (O (O r))))) =
      atR qL l (I (O (O (O (I (I r)))))) := framed_run e l r
  rw [show 13 = 12+1 by rfl, run_add, h]
  rfl

private theorem returnMarks (n : Nat) (l r : Side) :
    run machine n (atL qA (ones n l) r) =
      atL qA l (ones n r) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have tick : run machine 1 (atL qA (ones (n+1) l) r) =
        atL qA (ones n l) (I r) := by rfl
    rw [show run machine (n+1) = run machine (1+n) by rw [Nat.add_comm n 1],
        run_add, tick, ih]
    unfold ones I
    rw [last_bit]

private theorem shorten (n j : Nat) :
    run machine (6*(n+1)+13) (setup (n+1) j) = setup n (j+1) := by
  have enter : run machine 1 (setup (n+1) j) =
      atR qK (O blank) (O (O (ones (n+1) (O (O (packets j)))))) := by
    rw [blank_head]
    rfl
  rw [show 6*(n+1)+13 = 1+(5*(n+1)+(13+n)) by omega,
      run_add, enter, run_add, shiftMarks, run_add]
  change run machine n
    (run machine 13 (atR qK (O (I (ones n blank))) (O (O (O (O (packets j))))))) = _
  rw [packetTurn, returnMarks]
  rfl

private theorem shortenAll (n j : Nat) :
    run machine (3*n^2+16*n) (setup n j) = setup 0 (n+j) := by
  induction n generalizing j with
  | zero => rw [Nat.zero_add j]; rfl
  | succ n ih =>
    have cost : 3*(n+1)^2+16*(n+1) = (6*(n+1)+13)+(3*n^2+16*n) := by
      simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    rw [cost, run_add, shorten, ih, show n+(j+1) = n+1+j by omega]

-- A starts at −1, with two packets marked at 4, 5, 8, 9.
-- At the end of the turn the word begins at −8 and A is at 6.
private theorem passFrame (l r : Side) :
    run machine 77 (atR qA (zeros 8 l) (zeros 5 (I (I (O (O (I (I r)))))))) =
      atR qA (std.left (bars 2 ++ true :: word 3 [3,2]) (U.L (O l)))
        (V.R (V.R r)) := by
  have e : framed 77 qA (List.replicate 8 false)
      (List.replicate 5 false ++ [true,true,false,false,true,true]) =
      some (qA, [true,true,true,true,true,false,true,false,true,true,true,false,true,true,false],
        [false,true,false,true]) := by
    decide +kernel
  exact framed_run e l r

theorem packet_to_pass (W : Nat) (h : 6 ≤ W) :
    run machine (3*(W-4)^2+16*(W-4)+77) (setup (W-4) 0) =
      passCfg W 3 6 [3,2] := by
  rw [run_add, shortenAll, Nat.add_zero, show W-4 = W-6+2 by omega]
  have p := passFrame blank (packets (W-6))
  rw [blankZeros, blank_head] at p
  exact p

end Fib16
