
import odd_plus_is_opposite_parity

theorem odd_plus_odd_is_even (m n : ℕ)
    : is_odd m ∧ is_odd n → is_even (m + n) := by
  intro h
  have hm := h.left
  have hn := h.right
  have hp := odd_plus_is_opposite_parity m n hm
  unfold is_even
  rewrite [hp]
  change (if (n % 2).succ = (2 : ℕ)
          then (0 : ℕ)
          else (n % 2).succ) = 0
  unfold is_odd at hn
  rewrite [hn]
  rfl
