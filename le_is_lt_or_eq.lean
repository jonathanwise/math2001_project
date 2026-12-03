import natural_numbers


open Classical
theorem le_is_lt_or_eq {m n : ℕ} : (m ≤ n) → (m < n) ∨ (m = n) := by
  intro hle
  cases Classical.em (m = n)
  case inl h =>
    apply Or.intro_right
    exact h
  case inr h =>
    apply Or.inl
    unfold lt
    apply And.intro
    case left =>
      exact hle
    case right =>
      exact h
