import Std
import Fib16.ShortData
import Fib16.Examples

/-!
Optional checks for the examples in README.md and the finite data in
Fib16/Cycles.lean, Fib16/Tables/Small.lean and Appendix F of Paper/Fib16.tex.
After `lake build`, run `lake env lean --run Checks.lean` in the
repository root. Add `--emit` to print the seven packed
declarations instead. The proofs do not import this file.
-/

set_option autoImplicit false
open Fib16.Short

private def widths := [10, 20, 40, 80, 160, 320]

private def runText (x : Bool) (n : Nat) : String :=
  let letter := if x then "X" else "Y"
  if n == 1 then letter else letter ++ "^" ++ toString n

/-- Read the active word in physical order, after the final Y is erased. -/
private def refill (w : Nat) : String := Id.run do
  let mut text := ""
  let mut last := false
  let mut count := 0
  for x in (Fib16.Examples.tape w).dropLast do
    if last != x then
      text := text ++ runText last count ++ (if x then " " else "  ")
      last := x
      count := 0
    count := count + 1
  return text ++ runText last count

private def checkReadme : IO Unit := do
  let lines := (← IO.FS.readFile "README.md").splitOn "\n"
  unless lines.contains (Rad.compact Fib16.machine) do
    throw (IO.userError "README transition string differs from the Lean machine")
  for w in widths do
    let word := refill w
    unless lines.any (fun line => line.trimAscii == (toString w ++ "   " ++ word).toSlice) do
      throw (IO.userError s!"Expected refill for width {w} in README.md: {word}")
  IO.println "README transition string and six refill words match"

private def hex (n : Nat) := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- Construct the positive rows from the largest down. Each row starts
at zero and advances by right multiplication by a+1 until it repeats. -/
private def packedLine (w : Nat) : IO String := do
  let mut rows : Array (Array Nat) := (Array.replicate w #[]).set! 0 (Array.range w)
  for i in [1:w] do
    let a := w - i
    let mut row := #[0]
    for _ in [0:w] do
      let v := rows[row.back!]!
      let x := v[(a+1) % v.size]!
      if x == 0 then break
      unless row.back! < x && x < w do
        throw (IO.userError s!"Invalid step at width {w}, row {a}")
      row := row.push x
    rows := rows.set! a row

  -- Each directory word has 9 bits of length and 15 bits of offset.
  let mut directory := 0
  let mut cells := 0
  let mut offset := 0
  for a in [1:w] do
    let row := rows[a]!
    unless row.size < 512 && offset < 32768 do
      throw (IO.userError s!"Directory overflow at width {w}, row {a}")
    directory := directory ||| ((row.size + 512*offset) <<< (24*(a-1)))
    for x in row do
      cells := cells ||| (x <<< (9*offset))
      offset := offset + 1
  return s!"private def c{w} : Cycles := ⟨{w}, {hex directory}, {hex cells}⟩"

private def checkCycles (path : String) (sizes : List Nat) : IO Unit := do
  let lines := (← IO.FS.readFile path).splitOn "\n"
  for w in sizes do
    unless lines.contains (← packedLine w) do
      throw (IO.userError s!"Packed declaration for width {w} differs in {path}")
    IO.println s!"width {w} matches"

private def countCells (t : Store) (j n : Nat) :=
  ((List.range n).map fun r => (t (code j (r+1))).length).sum

/-- Count the four shared upper blocks once and each of the twelve
possible bottom blocks separately, as in Appendix F of Paper/Fib16.tex. -/
private def checkShort : IO Unit := do
  unless checks do throw (IO.userError "Short-row tests failed")
  let mut t : Store := fun _ => []
  let mut total := 0
  for j in [5,4,3,2] do
    let some u := upper t j | throw (IO.userError s!"Missing block {j}")
    t := u
    let n := countCells t j 48
    IO.println s!"upper {j} {n}"
    total := total + n
  for d in [64,128] do
    for a in [2,4,5] do
      for b in [4,5] do
        let some u := build t 1 d 192 a b 25 | throw (IO.userError "Missing bottom block")
        let n := countCells u 1 25
        IO.println s!"lower {d} {a} {b} {n}"
        total := total + n
  IO.println s!"total cells {total}"
  unless total == 4022 do throw (IO.userError "Expected 4022 short-row cells")

def main (args : List String) : IO Unit := do
  match args with
  | ["--emit"] => for w in widths ++ [512] do IO.println (← packedLine w)
  | [] =>
    checkReadme
    checkCycles "Fib16/Cycles.lean" widths
    checkCycles "Fib16/Tables/Small.lean" [512]
    checkShort
  | [path] => checkCycles path widths; checkShort
  | _ => throw (IO.userError "Usage: lean --run Checks.lean [--emit | path/to/Cycles.lean]")
