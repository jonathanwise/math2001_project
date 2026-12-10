import even_or_odd

theorem odd_iff_not_even {n:ℕ}
: is_odd n ↔ ¬ is_even n := by
  constructor
  · intro ho
    intro he
    unfold is_odd at ho
    unfold is_even at he
    rw [ho] at he
    cases he
  · intro h
    have h1 := even_or_odd n
    cases h1 with
    | inl he =>
      exfalso
      exact h he
    | inr ho =>
      exact ho
