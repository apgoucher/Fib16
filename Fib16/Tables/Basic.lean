import Fib16.FiniteActions

/-!
# Mixed widths and ordinary Laver tables

At arbitrary positive width the evaluator uses the raw row recurrence.
At powers of two the same rows evaluate the finite left-distributive
operation. The bridge uses a single transport lemma which also handles
projection from a mixed width to a regular divisor.
-/
set_option autoImplicit false
namespace Laver
open Fib16

theorem down {d : Nat} (_hd : 0 < d) {P : Nat → Prop} (zero : P 0)
    (step : ∀ a, 0 < a → a < d → (∀ x, x < d → (x = 0 ∨ a < x) → P x) → P a) :
    ∀ a, a < d → P a :=
  row_induction P zero fun a ha hne => step a (Nat.pos_of_ne_zero hne) ha

/-- At width zero we extend the zero-row convention b % 0 = b. -/
def op (d a b : Nat) := if d = 0 then b else raw d a b

private theorem op_pos {d : Nat} (hd : 0 < d) (a b : Nat) :
    op d a b = raw d a b := ite_eq_right (Nat.ne_of_gt hd)

private theorem outside {d a : Nat} (hd : 0 < d) (ha : d ≤ a) (b : Nat) :
    op d a b = 0 := by
  rw [op_pos hd, raw, Nat.sub_eq_zero_of_le ha]
  rfl

@[simp] theorem op_zero (d b : Nat) : op d 0 b = b % d := by
  cases d with
  | zero => simp [op]
  | succ k => exact raw_zero _ (Nat.succ_pos k) b

@[simp] theorem op_col_zero (d a : Nat) : op d a 0 = 0 := by
  cases d with
  | zero => rfl
  | succ k =>
    rcases Nat.lt_or_ge a (k+1) with ha|ha
    · exact raw_at_zero ha
    · exact outside (Nat.succ_pos k) ha 0

theorem op_lt {d : Nat} (hd : 0 < d) (a b : Nat) : op d a b < d := by
  rcases Nat.lt_or_ge a d with ha|ha
  · rw [op_pos hd]
    exact (raw_bounds ha b).1
  · rw [outside hd ha]
    exact hd

theorem op_rise {d a : Nat} (ha : a < d) (b : Nat) :
    op d a b = 0 ∨ a < op d a b := by
  rw [op_pos (Nat.zero_lt_of_lt ha)]
  exact (raw_bounds ha b).2

theorem op_one {d a : Nat} (ha : a < d) : op d a 1 = (a+1) % d :=
  (op_pos (Nat.zero_lt_of_lt ha) a 1).trans (raw_at_one ha)

theorem op_step {d a : Nat} (ha : a < d) (b : Nat) :
    op d a (b+1) = op d (op d a b) (a+1) := by
  simpa only [op_pos (Nat.zero_lt_of_lt ha)] using raw_succ ha b

theorem restart {d a p : Nat} (ha : a < d) (hp : op d a p = 0) (b : Nat) :
    op d a (p+b) = op d a b := by
  simp only [op_pos (Nat.zero_lt_of_lt ha)] at hp ⊢
  exact raw_periodic ha hp b

theorem reduce {d a p : Nat} (ha : a < d) (hp : op d a p = 0) (b : Nat) :
    op d a (b % p) = op d a b := by
  simp only [op_pos (Nat.zero_lt_of_lt ha)] at hp ⊢
  exact (raw_reduce ha hp b).symm

theorem rise_block {d a i : Nat} (ha : a < d) (j : Nat)
    (hn : ∀ l, 0 < l → l ≤ j → op d a (i+l) ≠ 0) :
    op d a i + j ≤ op d a (i+j) := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j prev =>
    have lower := prev fun l hl hj => hn l hl (Nat.le_succ_of_le hj)
    have grow := op_rise (op_lt (Nat.zero_lt_of_lt ha) a (i+j)) (a+1)
    rw [← op_step ha] at grow
    exact Nat.lt_of_le_of_lt lower
      (grow.resolve_left (hn _ (Nat.succ_pos j) (Nat.le_refl _)))

theorem residue_twice {x d : Nat} (hx : x < d * 2) (h : x % d = 0) : x = 0 ∨ x = d :=
  FiniteTable.multiple_below_twice hx h

def Regular (d : Nat) : Prop := ∀ a, a < d → op d a d = 0
def table (s a b : Nat) := op (2^s) (a % 2^s) b

/-- A row system with the same recursion and rows indexed modulo d
reads the residues of any larger raw system of width divisible by d. -/
private theorem transport {d D : Nat} (hD : 0 < D) (hd : d ∣ D)
    (g : Nat → Nat → Nat) (identity : ∀ b, g 0 b = b % d)
    (column : ∀ x, g x 0 = 0)
    (step : ∀ x y, g x (y+1) = g (g x y) (x+1))
    (left : ∀ x y, g (x % d) y = g x y) :
    ∀ a, a < D → ∀ b, op D a b % d = g a b := by
  refine down hD ?_ ?_
  · intro b
    rw [op_zero, identity, Nat.mod_mod_of_dvd _ hd]
  · intro a _ ha recRow b
    induction b with
    | zero => rw [op_col_zero, Nat.zero_mod, column]
    | succ b prev =>
      have move := recRow _ (op_lt hD a b) (op_rise ha b) (a+1)
      rw [op_step ha, move, step a b, ← prev, left]

theorem table_mul (s a b : Nat) : table s a b = (tables s).mul a b := by
  let T := tables s
  have ha := Nat.mod_lt a T.positive
  have eq := transport T.positive (Nat.dvd_refl _) T.mul T.zero_mul T.mul_zero
    T.row_recurrence T.mul_mod_left _ ha b
  rw [Nat.mod_eq_of_lt (op_lt T.positive _ _), T.mul_mod_left] at eq
  exact eq

theorem projection {D d : Nat} (hd : 0 < d) (hD : 0 < D)
    (hdiv : d ∣ D) (reg : Regular d) :
    ∀ a, a < D → ∀ b, op D a b % d = op d (a % d) b := by
  refine transport hD hdiv (fun x y => op d (x%d) y) ?_ ?_ ?_ ?_
  · intro b
    simp
  · intro a
    simp
  · intro x y
    have hr := Nat.mod_lt x hd
    have ho := op_lt hd (x%d) y
    have h := reduce ho (reg _ ho)
    change op d (x%d) (y+1) = op d (op d (x%d) y%d) (x+1)
    rw [op_step hr, Nat.mod_eq_of_lt ho, ← h (x+1), ← h (x%d+1), Nat.mod_add_mod]
  · intro x y
    simp

theorem regular (s : Nat) : Regular (2^s) := by
  intro a ha
  have eq := table_mul s a (2^s)
  unfold table at eq
  rw [Nat.mod_eq_of_lt ha] at eq
  rw [eq, ← (tables s).mul_mod_right a (2^s), Nat.mod_self, (tables s).mul_zero]

theorem project {r s : Nat} (h : r ≤ s) (a b : Nat) :
    table s a b % 2^r = table r a b := by
  simp only [table_mul]
  exact (tables s).projection (tables r) (Nat.pow_dvd_pow 2 h) a b

theorem table_lt (s a b : Nat) : table s a b < 2^s := by
  rw [table_mul]
  exact (tables s).mul_lt a b

@[simp] theorem table_zero (s b : Nat) : table s 0 b = b % 2^s := by
  rw [table_mul]
  exact (tables s).zero_mul b

@[simp] theorem table_col_zero (s a : Nat) : table s a 0 = 0 := by
  rw [table_mul]
  exact (tables s).mul_zero a

@[simp] theorem table_mod_left (s a b : Nat) : table s (a % 2^s) b = table s a b := by
  simp only [table_mul]
  exact (tables s).mul_mod_left a b

@[simp] theorem table_mod_right (s a b : Nat) : table s a (b % 2^s) = table s a b := by
  simp only [table_mul]
  exact (tables s).mul_mod_right a b

theorem table_one (s a : Nat) : table s a 1 = (a+1) % 2^s := by
  rw [table_mul]
  exact (tables s).mul_one a

theorem table_step (s a b : Nat) : table s a (b+1) = table s (table s a b) (a+1) := by
  simp only [table_mul]
  exact (tables s).row_recurrence a b

theorem table_rise {s a : Nat} (ha : a < 2^s) (b : Nat) :
    table s a b = 0 ∨ a < table s a b := by
  rw [table_mul]
  exact (tables s).row_grows a b ha

theorem ld (s a b c : Nat) :
    table s a (table s b c) = table s (table s a b) (table s a c) := by
  simp only [table_mul]
  exact (tables s).mul_distrib a b c

end Laver
