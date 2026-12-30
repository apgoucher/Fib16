import Std

/-!
# Binary Turing machines with a two-sided tape

We follow Beren's Rush16 conventions for the two streams, head positions,
transition count and compact transcription. The right stream starts at
the head. The left stream starts at its immediate neighbour and runs
outwards. A working state is in Fin n, and none denotes the external halt.
-/
set_option autoImplicit false

namespace Rad

abbrev Side := Nat → Bool
def blank : Side := fun _ => false
def cons (b : Bool) (s : Side) : Side
  | 0 => b
  | i+1 => s i
def tail (s : Side) : Side := fun i => s (i+1)
abbrev O := cons false
abbrev I := cons true

theorem restore (s : Side) : cons (s 0) (tail s) = s := by
  funext i
  cases i <;> rfl

theorem blank_head : O blank = blank := restore blank

def bits (b : Bool) : Nat → Side → Side
  | 0, s => s
  | i+1, s => cons b (bits b i s)
abbrev ones := bits true
abbrev zeros := bits false

theorem bits_add (b : Bool) (i j : Nat) (s : Side) :
    bits b (i+j) s = bits b i (bits b j s) := by
  induction i with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.succ_add]; exact congrArg (cons b) ih

theorem last_bit (b : Bool) (i : Nat) (s : Side) :
    bits b i (cons b s) = bits b (i+1) s :=
  (bits_add b i 1 s).symm

inductive Dir where | L | R deriving Repr, DecidableEq

structure Act (n : Nat) where
  bit : Bool
  dir : Dir
  dest : Option (Fin n)
  deriving Repr, DecidableEq

abbrev Table (n : Nat) := Fin n → Bool → Act n

structure Cfg (n : Nat) where
  state : Option (Fin n)
  left : Side
  right : Side

variable {n : Nat}

/-- At a cut between streams, read the nearest cell to its right. -/
def atR (q : Fin n) (l r : Side) : Cfg n := ⟨some q, l, r⟩

/-- Read the nearest cell to the left of the cut. -/
def atL (q : Fin n) (l r : Side) : Cfg n := ⟨some q, tail l, cons (l 0) r⟩

def start (hn : 0 < n) : Cfg n := atR ⟨0, hn⟩ blank blank

/-- Here l and r exclude the scanned cell. A halting instruction
writes its bit and moves the head just like any other instruction. -/
def applyAct (a : Act n) (l r : Side) : Cfg n :=
  match a.dir with
  | .L => ⟨a.dest, tail l, cons (l 0) (cons a.bit r)⟩
  | .R => ⟨a.dest, cons a.bit l, r⟩

def step (M : Table n) (c : Cfg n) : Cfg n :=
  match c.state with
  | none => c
  | some q => applyAct (M q (c.right 0)) c.left (tail c.right)

def run (M : Table n) : Nat → Cfg n → Cfg n
  | 0, c => c
  | t+1, c => run M t (step M c)

theorem run_add (M : Table n) (i j : Nat) (c : Cfg n) :
    run M (i+j) c = run M j (run M i c) := by
  induction i generalizing c with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.succ_add]; exact ih (step M c)

theorem run_stop {c : Cfg n} (e : c.state = none) (M : Table n) (i : Nat) :
    run M i c = c := by
  have fixed : step M c = c := by simp [step, e]
  induction i with
  | zero => rfl
  | succ i ih => rw [run, fixed, ih]

variable {M : Table n} {c d e : Cfg n} {i j : Nat}

theorem before_live (live : (run M j c).state ≠ none) (le : i ≤ j) :
    (run M i c).state ≠ none := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  intro stop
  apply live
  rw [run_add, run_stop stop, stop]

/-- The time t includes the transition into the halting state. -/
def First (M : Table n) (c : Cfg n) (t : Nat) : Prop :=
  (run M t c).state = none ∧ ∀ i < t, (run M i c).state ≠ none

theorem First.unique {t u : Nat} (p : First M c t) (q : First M c u) : t = u := by
  rcases Nat.lt_trichotomy t u with lt | eq | gt
  · exact (q.2 t lt p.1).elim
  · exact eq
  · exact (p.2 u gt q.1).elim

theorem first_of_last {t : Nat} (p : run M t c = d)
    (live : d.state ≠ none) (stop : (step M d).state = none) : First M c (t+1) := by
  subst d
  refine ⟨?_, fun _ h => before_live live (Nat.le_of_lt_succ h)⟩
  rw [run_add]
  exact stop

def Path (M : Table n) (c : Cfg n) (k : Nat) (d : Cfg n) : Prop :=
  ∃ t, k ≤ t ∧ run M t c = d

theorem Path.refl (M : Table n) (c : Cfg n) : Path M c 0 c :=
  ⟨0, Nat.le_refl _, rfl⟩

theorem Path.trans (a : Path M c i d) (b : Path M d j e) : Path M c (i+j) e := by
  obtain ⟨s, hs, rfl⟩ := a
  obtain ⟨t, ht, rfl⟩ := b
  exact ⟨s+t, Nat.add_le_add hs ht, run_add _ _ _ _⟩

theorem Path.weaken (a : Path M c i d) (h : j ≤ i) : Path M c j d := by
  obtain ⟨t, ht, path⟩ := a
  exact ⟨t, Nat.le_trans h ht, path⟩

/-! ## The finite maximum defining BB

Enumerate actions, then pairs of actions, then one pair for each
working state. The enumeration is finite and explicit. Choosing a
duration for each table uses classical logic. -/

private def actions (n : Nat) : List (Act n) :=
  let dests := none :: (List.finRange n).map some
  [false, true].flatMap fun b =>
    [Dir.L, Dir.R].flatMap fun d => dests.map fun q => ⟨b,d,q⟩

private theorem mem_actions (a : Act n) : a ∈ actions n := by
  obtain ⟨b,d,q⟩ := a
  refine List.mem_flatMap.mpr ⟨b, by cases b <;> simp, ?_⟩
  refine List.mem_flatMap.mpr ⟨d, by cases d <;> simp, ?_⟩
  exact List.mem_map.mpr ⟨q, by cases q <;> simp, rfl⟩

private def rows (n : Nat) : List (Bool → Act n) :=
  (actions n).flatMap fun a =>
    (actions n).map fun b bit => if bit then b else a

private theorem mem_rows (f : Bool → Act n) : f ∈ rows n := by
  refine List.mem_flatMap.mpr ⟨f false, mem_actions _, ?_⟩
  refine List.mem_map.mpr ⟨f true, mem_actions _, ?_⟩
  funext bit
  cases bit <;> rfl

private def vectors {α : Type} (alphabet : List α) : (k : Nat) → List (Fin k → α)
  | 0 => [Fin.elim0]
  | k+1 => alphabet.flatMap fun head =>
      (vectors alphabet k).map fun rest => Fin.cases head rest

private theorem mem_vectors {α : Type} (alphabet : List α) (all : ∀ a, a ∈ alphabet)
    (f : Fin n → α) : f ∈ vectors alphabet n := by
  induction n with
  | zero =>
    exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ n ih =>
    rw [vectors]
    refine List.mem_flatMap.mpr ⟨f 0, all _, ?_⟩
    refine List.mem_map.mpr ⟨fun i => f i.succ, ih _, ?_⟩
    funext i
    cases i using Fin.cases <;> rfl

def Attains (n t : Nat) : Prop :=
  ∃ (hn : 0 < n) (M : Table n), First M (start hn) t

private noncomputable def duration (M : Table n) : Nat := by
  classical
  exact if h : ∃ t, ∃ hn : 0 < n, First M (start hn) t then h.choose else 0

private theorem duration_eq {hn : 0 < n} {t : Nat} (halt : First M (start hn) t) :
    duration M = t := by
  have h : ∃ t, ∃ hn : 0 < n, First M (start hn) t := ⟨t,hn,halt⟩
  rw [duration, dite_eq_left h]
  obtain ⟨_, stop⟩ := h.choose_spec
  exact stop.unique halt

/-- Give a nonhalting table score zero. The extra zero also covers n=0. -/
private noncomputable def scores (n : Nat) : List Nat :=
  0 :: (vectors (rows n) n).map duration

private theorem nonempty (n : Nat) : scores n ≠ [] := List.cons_ne_nil _ _

noncomputable def BB (n : Nat) : Nat := (scores n).max (nonempty n)

theorem le_BB {t : Nat} (h : Attains n t) : t ≤ BB n := by
  obtain ⟨_, p, halt⟩ := h
  apply List.le_max_of_mem (l := scores n)
  exact List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨p, mem_vectors _ mem_rows p, duration_eq halt⟩)

theorem BB_witness : BB n = 0 ∨ Attains n (BB n) := by
  have m : BB n ∈ scores n := List.max_mem (nonempty n)
  rcases List.mem_cons.mp m with zero | mem
  · exact Or.inl zero
  obtain ⟨p, _, eq⟩ := List.mem_map.mp mem
  rw [← eq, duration]
  split
  · rename_i h
    obtain ⟨hn, halt⟩ := h.choose_spec
    exact Or.inr ⟨hn,p,halt⟩
  · exact Or.inl rfl

theorem BB_attained (hn : 0 < n) : Attains n (BB n) := by
  have one : Attains n 1 := by
    refine ⟨hn, fun _ _ => ⟨false,.R,none⟩, ?_⟩
    exact first_of_last (d := start hn) (t := 0) rfl (by simp [start, atR]) rfl
  exact BB_witness.resolve_left (Nat.ne_of_gt (le_BB one))

end Rad

namespace Rad


private def triple (a : Act 16) : List Char :=
  let bit := if a.bit then '1' else '0'
  let move := match a.dir with | .L => 'L' | .R => 'R'
  let next := match a.dest with
    | none => '-'
    | some q => Char.ofNat ('A'.toNat + q.val)
  [bit, move, next]

/-- Standard A through P ordering, with the zero instruction first. -/
def compact (M : Table 16) : String :=
  let row := fun q => triple (M q false) ++ triple (M q true)
  String.ofList (List.intercalate ['_'] ((List.finRange 16).map row))

end Rad
