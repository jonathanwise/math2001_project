import natural_numbers
import lt_is_le
import le_trans
import plus_eq_zero_is_zero
import eq_plus_same_is_zero

theorem lt_le_is_lt {m n p : ℕ} ( h1 : m < n ) ( h2 : n ≤ p )
: m < p := by
  unfold lt at h1
  unfold lt
  cases h1 with
  | intro hle hne =>
    constructor
    · exact le_trans m n p hle h2
    · intro heq
      unfold le at hle
      unfold le at h2
      cases hle with
      | intro a ha =>
        cases h2 with
        | intro b hb =>
          have h3 : m + (b + a) = m := by
            rw [plus_comm m (b + a)]
            rw [← plus_assoc, ha, hb, ← heq]
          have h4 : b + a = 0 := by
            exact eq_plus_same_is_zero h3
          have h5 : a = 0 := by
            exact plus_eq_zero_is_zero h4
          rw [h5] at ha
          exact hne ha
