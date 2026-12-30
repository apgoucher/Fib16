import Fib16.Machine

/-!
# Tile scans and the packet turn

The head of a tile list is physically rightmost. A rightward scan
therefore sees the tail first. Both exterior streams are arbitrary.
-/
set_option autoImplicit false
namespace Fib16
open Rad
open Tape (Code U std temp lastCopy)
open Hist (bars)

private theorem scanRight {q : Fin 16} {out : Code}
    (tile : ∀ l r b, run machine 2 (atR q l ((std.part b).R r)) =
      atR q ((out.part b).L l) r)
    (u : List Bool) (l r : Side) :
    run machine (2 * u.length) (atR q l (std.right u r)) =
      atR q (out.left u l) r := by
  induction u generalizing r with
  | nil => rfl
  | cons b u ih =>
    rw [List.length_cons, Nat.mul_succ, run_add, Code.right, ih, tile, Code.left]

theorem scanF (u : List Bool) (l r : Side) :
    run machine (2 * u.length) (atR qF l (std.right u r)) =
      atR qF (std.left u l) r :=
  scanRight (fun _ _ b => by cases b <;> rfl) u l r

theorem scanC (u : List Bool) (l r : Side) :
    run machine (2 * u.length) (atR qC l (std.right u r)) =
      atR qC (temp.left u l) r :=
  scanRight (fun _ _ b => by cases b <;> rfl) u l r

theorem scanK (u : List Bool) (l r : Side) :
    run machine (2 * u.length) (atL qK (temp.left u l) r) =
      atL qK l (std.right u r) := by
  induction u generalizing r with
  | nil => rfl
  | cons b u ih =>
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm (2 * u.length), run_add,
      Code.left, Code.right]
    cases b <;> exact ih _

private theorem scanY {q : Fin 16}
    (tile : ∀ l r, run machine 2 (atL q (U.L l) r) = atL q l (U.R r))
    (k : Nat) (l r : Side) :
    run machine (2 * k) (atL q (std.ls k l) r) = atL q l (std.rs k r) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (2 * k), run_add]
    change run machine (2 * k) (run machine 2 (atL q (U.L (std.ls k l)) r)) = _
    rw [tile, ih]
    exact congrArg (atL q l) (lastCopy U.R k r)

theorem scanAY (k : Nat) (l r : Side) :
    run machine (2 * k) (atL qA (std.ls k l) r) = atL qA l (std.rs k r) :=
  scanY (fun _ _ => rfl) k l r

theorem scanMY (k : Nat) (l r : Side) :
    run machine (2 * k) (atL qM (std.ls k l) r) = atL qM l (std.rs k r) :=
  scanY (fun _ _ => rfl) k l r

theorem scanKY (k : Nat) (l r : Side) :
    run machine (2 * k) (atL qK (std.ls k l) r) = atL qK l (std.rs k r) :=
  scanY (fun _ _ => rfl) k l r

theorem rs_ones (k : Nat) (r : Side) : std.rs k r = ones (2*k) r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ]
    exact congrArg U.R ih

/-- C0 J0 I1 writes a Y. A pending packet supplies one additional Y. -/
private theorem packetTurn (r : Nat) (l : Side) :
    run machine 3 (atR qC l (packets r)) =
      atL qM l (U.R (std.rs (min 1 r) (packets (r-1)))) := by
  cases r <;> rfl

/-- Return across the original trailing Ys after appending at the right edge. -/
theorem growCap (k r : Nat) (l : Side) :
    run machine (4*k+3) (atR qC l (std.rs k (packets r))) =
      atL qM l (U.R (std.rs (k + min 1 r) (packets (r-1)))) := by
  have go := scanC (bars k) l (packets r)
  rw [Code.right_bars, Code.left_bars,
    show (bars k).length = k from List.length_replicate] at go
  change run machine (2*k) _ = atR qC (std.ls k l) (packets r) at go
  rw [show 4*k+3 = 2*k + (3+2*k) by omega, run_add, go, run_add, packetTurn, scanMY]
  refine congrArg (atL qM l) ?_
  cases r with
  | zero => exact lastCopy U.R k blank
  | succ r =>
    exact (lastCopy U.R k (U.R (packets r))).trans (lastCopy U.R (k+1) (packets r))

end Fib16
