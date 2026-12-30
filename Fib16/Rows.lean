import Fib16.Tables.Congruence

/-! Finite rows for the fixed initial segment of the Fibonacci trial. -/
set_option autoImplicit false
namespace Fib16
open Laver Astra Astra.Table

def Z (s : Nat) := table s 14 5
def U (s : Nat) := table s (Z s) 9
def X2 (s : Nat) := table s (U s) 9
def X3 (s : Nat) := table s (X2 s) 9
def X4 (s : Nat) := table s (X3 s) 9
def V (s : Nat) := table s (X4 s) 9
def Q (s : Nat) := table s (V s) 9
def G (s : Nat) := table s (Q s) 6
def H (s : Nat) := table s (G s) 6
def I (s : Nat) := table s (H s) 6
def theta (s : Nat) := act s (G s) (act s 5 2)

end Fib16
