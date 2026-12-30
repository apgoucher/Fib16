import Fib16.Tables.Basic

/-!
The operation on row indices induced by composing two rows.
The row recurrence suffices once we know the successor of the new index.
-/

set_option autoImplicit false
namespace Laver

/-- Take the cyclic predecessor of the composite row's first entry. -/
def comp (s a b : Nat) : Nat := (table s a (b+1) + (2^s - 1)) % 2^s

theorem comp_lt (s a b : Nat) : comp s a b < 2^s :=
  Nat.mod_lt _ (Nat.two_pow_pos s)

private theorem comp_succ (s a b : Nat) :
    (comp s a b + 1) % 2^s = table s a (b+1) := by
  have wrap : 2^s - 1 + 1 = 2^s := Nat.sub_add_cancel (Nat.two_pow_pos _)
  unfold comp
  rw [Nat.mod_add_mod, Nat.add_assoc, wrap, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (table_lt ..)

/-- The successor of a composite index can be used in any column. -/
private theorem comp_col (s x a b : Nat) :
    table s x (comp s a b + 1) = table s x (table s a (b+1)) := by
  exact (table_mod_right s x _).symm.trans (congrArg (table s x) (comp_succ s a b))

theorem comp_table (s a b c : Nat) :
    table s (comp s a b) c = table s a (table s b c) := by
  induction c with
  | zero => rw [table_col_zero, table_col_zero, table_col_zero]
  | succ c ih =>
    rw [table_step, ih, comp_col, table_step s b c]
    exact (ld s a (table s b c) (b+1)).symm

theorem comp_assoc (s a b c : Nat) :
    comp s (comp s a b) c = comp s a (comp s b c) :=
  congrArg (fun z => (z + (2^s-1)) % 2^s)
    ((comp_table s a b (c+1)).trans (comp_col s a b c).symm)

theorem comp_zero (s a : Nat) : comp s a 0 = a % 2^s ∧ comp s 0 a = a % 2^s := by
  have step : ((a+1)%2^s + (2^s-1))%2^s = a%2^s := by
    have wrap : 1 + (2^s-1) = 2^s := Nat.add_sub_of_le (Nat.two_pow_pos s)
    rw [Nat.mod_add_mod, Nat.add_assoc, wrap, Nat.add_mod_right]
  unfold comp
  rw [table_one, table_zero]
  exact ⟨step, step⟩

theorem comp_intertwine (s a b : Nat) : comp s (table s a b) a = comp s a b :=
  congrArg (fun z => (z + (2^s-1)) % 2^s) (table_step s a b).symm

end Laver
