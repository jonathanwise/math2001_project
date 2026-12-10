import natural_numbers
import lt_succ_is_le
import lt_then_succ_lt

open Classical
theorem remainder_lt_modulus ( m n : ℕ ) ( h : m > 0 )
: n % m < m := by
  induction n with
  | zero =>
    exact h
  | succ n ih =>
    unfold remainder
    by_cases h1 : (n % m).succ = m
    · rw [ite_eq_left h1]
      exact h
    · rw [ite_eq_right h1]
      unfold lt
      constructor
      · apply lt_succ_is_le
        apply lt_then_succ_lt
        exact ih
      · exact h1
