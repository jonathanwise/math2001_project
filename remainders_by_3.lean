import natural_numbers

theorem remainders_by_3 (n : ℕ)
: n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2
:= by
  induction n with
  | zero =>
    left
    rfl
  | succ n ih =>
    cases ih with
    | inl h =>
      right
      left
      unfold remainder
      rewrite [h]
      rfl
    | inr h =>
      cases h with
      | inl h1 =>
        right
        right
        unfold remainder
        rewrite [h1]
        rfl
      | inr h2 =>
        left
        unfold remainder
        rewrite [h2]
        rfl
