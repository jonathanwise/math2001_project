import natural_numbers
import peano

theorem ne_succ ( n : ℕ )
: n ≠ n.succ := by
 induction n with
  | zero =>
    intro h
    cases h
  | succ k ih =>
    intro h
    injection h with h'
    exact ih h'
