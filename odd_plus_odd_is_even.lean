import odd_plus_is_opposite_parity

theorem odd_plus_odd_is_even (m n : ℕ)
: is_odd m ∧ is_odd n → is_even (m + n)
:= by
  intro h
  obtain ⟨hm, hn⟩ := h
  have h1 := odd_plus_is_opposite_parity m n hm
  unfold is_even
  rw [h1]
  change (if (n % 2).succ = 2 then 0 else (n % 2).succ) = 0
  rw [hn]
  have h2 : ℕ.succ 1 = 2 := rfl
  rw [if_pos h2]
