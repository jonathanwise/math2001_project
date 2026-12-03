
import even_plus_is_same_parity

theorem even_plus_odd_is_odd (m n : ℕ)
    : is_even m ∧ is_odd n → is_odd (m + n) := by
  intro h
  have hm := h.left
  have hn := h.right
  have hp := even_plus_is_same_parity m n hm
  unfold is_odd
  rewrite [hp]
  exact hn
