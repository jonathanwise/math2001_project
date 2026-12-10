import natural_numbers
import lt_le_is_lt
import plus_comm
import lt_succ
import succ_plus
import zero_plus

theorem lt_then_succ_le { a b : ℕ }
: a < b → a.succ ≤ b := by
  intro h
  unfold lt at h
  cases h with
  | intro hle hne =>
    unfold le at hle
    unfold le
    cases hle with
    | intro k hk =>
      cases k with
      | zero =>
        exfalso
        exact hne hk
      | succ k =>
        apply Exists.intro k
        rw [plus_succ]
        exact hk

theorem succ_le_then_lt { a b : ℕ }
: a.succ ≤ b → a < b := by
  intro h
  have h1 : a < a.succ := by
    apply lt_succ
  exact lt_le_is_lt h1 h
