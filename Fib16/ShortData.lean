import Fib16.Tables.Basic

/-!
# Finite mixed-width certificate for the last three Fibonacci factors

See Appendix F of Paper/Fib16.tex for the row argument. At width 5D a code 64(5−j)+r
stands for jD−r, with 5D represented by zero. All computations use these
codes and small representatives for D.
-/

namespace Fib16.Short
open Laver

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def code (j r : Nat) := 64*(5-j)+r

def val (D x : Nat) :=
  if x = 0 then 0 else (5-x/64)*D-x%64

abbrev Store := Nat → List Nat

/-- Columns y + n*z of a previously certified row, with 320 signalling failure. -/
def rd (t : Store) (x y n : Nat) : Nat :=
  let v := t x
  let p := v.length
  if 0 < p ∧ n % p = 0 then v[y % p]?.getD 320 else 320

def answer (j a b i : Nat) :=
  if i = 1 then a else if i = 2 then (if j = 1 then b else 5)
  else if i = 3 then (if j % 2 = 0 then 5 else 4)
  else 5

def next (t : Store) (j d m a b r x : Nat) : Nat :=
  if x % 64 = 0 then
    let i := 5-x/64
    if j ≤ i ∧ i ≤ 4 then code (answer j a b i) (r-1) else 320
  else rd t x (j*d+1-r) (j*m)

def climb (f : Nat → Nat) : Nat → Nat → Option (List Nat)
  | 0, x => if x = 0 then some [] else none
  | n+1, x =>
    if x = 0 then some []
    else if x < 320 then (climb f n (f x)).map (x :: ·)
    else none

def store (t : Store) (c : Nat) (v : List Nat) : Store :=
  fun x => if x = c then v else t x

def build (t : Store) (j d m a b : Nat) : Nat → Option Store
  | 0 => some t
  | n+1 => do
    let s ← build t j d m a b n
    let c := code j (n+1)
    let v ← climb (next s j d m a b (n+1)) 96 (c-1)
    return store s c (0::v)

def upper (t : Store) (j : Nat) := build t j 64 64 0 0 48

def selfTest (t : Store) (j d m : Nat) :=
  rd t (code j 25) (j*d-25) (j*m) == 8

def incTest (t : Store) (j : Nat) :=
  (List.range 48).all fun n => rd t (code j (n+1)) 64 0 == 0

def jumpTest (t : Store) :=
  rd t (code 3 48) 33 96 == code 4 47 &&
  rd t (code 3 48) 65 96 == code 5 47

def lower (t : Store) (d a b : Nat) :=
  (build t 1 d 192 a b 25).any fun u => selfTest u 1 d 192

def lowAll (t : Store) :=
  [64,128].all fun d => [2,4,5].all fun a => [4,5].all fun b => lower t d a b

def tiny (t : Store) :=
  rd t 8 7 8 == 1 && rd t 8 3 0 == 5 &&
  rd t 1 0 1 == 0 && rd t 5 2 0 == 0

def checks : Bool :=
  (upper (fun _ => []) 5).any fun t5 =>
  (upper t5 4).any fun t4 =>
  (upper t4 3).any fun t3 =>
  incTest t3 5 && incTest t3 4 && jumpTest t3 &&
  (upper t3 2).any fun t2 =>
  incTest t2 2 && tiny t2 &&
  selfTest t2 5 64 64 && selfTest t2 4 64 64 &&
  selfTest t2 3 64 64 && selfTest t2 2 64 64 && lowAll t2

theorem checked : checks = true := by decide +kernel

end Fib16.Short
