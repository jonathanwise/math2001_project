import natural_numbers

theorem remainders_by_2 (n : ℕ)
: n%2 = 0 ∨ n%2 = 1
:= by
  induction n with
  | zero =>
    left
    rfl
  | succ n ih =>
    cases ih with
    | inl h =>
      right
      unfold remainder
      rewrite [h]
      rfl
    | inr h =>
      left
      unfold remainder
      rewrite [h]
      rfl
