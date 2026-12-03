import natural_numbers
import peano

theorem ne_succ ( n : ℕ )
: n ≠ n.succ := by
  induction n using ℕ.rec
  case zero =>
    intro h
    apply zero_not_succ ℕ.zero
    show ℕ.zero = ℕ.zero.succ
    exact h
  case succ n ih =>
    intro h
    apply ih
    apply succ_inj
    exact h
