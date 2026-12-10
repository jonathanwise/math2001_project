import natural_numbers
import le_trans
import lt_is_le
import lt_le_is_lt

theorem le_lt_is_lt { m n p : ℕ } ( h1 : m ≤ n ) ( h2 : n < p ) : m < p := by
  unfold lt
  constructor
  · apply le_trans m n p
    exact h1
    apply lt_is_le
    exact h2
  · intro heq
    have h3 : p ≤ n := by
      rw [← heq]
      exact h1
    have h4 : n < n := by
      exact lt_le_is_lt h2 h3
    unfold lt at h4
    cases h4 with
    | intro hle hne =>
      apply hne
      rfl
