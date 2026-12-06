import parity
import plus_zero
import plus_succ
import plus_comm

theorem remainder_helper (m n k : ℕ)
:n%2 = k%2 → (m+n)%2 = (m+k)%2
:= by
  intro h
  induction m
  case zero =>
    exact h
  case succ m ih =>
    change(ℕ.succ (m+n))%2 = (ℕ.succ (m+k))%2
    simp only[remainder]
    rewrite[ih]
    rfl

theorem even_plus_is_same_parity (m n : ℕ)
: is_even m → (m+n)%2 = n%2
:= by
  intro hm
  unfold is_even at hm
  have h: m%2 = (0 : ℕ)%2 := hm
  have he := remainder_helper n m 0 h
  rewrite [plus_comm m n]
  rewrite [he]
  rewrite [plus_comm n 0]
  rfl
