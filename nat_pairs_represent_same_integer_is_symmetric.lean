import natural_numbers
import nat_pairs_represent_same_integer
import plus_comm

open _root_ renaming nat_pairs_represent_same_integer → R

theorem nat_pairs_represent_same_integer_is_symmetric { x y : ℕ × ℕ } : R x y → R y x := by
  intro h
  unfold nat_pairs_represent_same_integer at h ⊢
  obtain ⟨n, hn⟩ := h
  exists n
  rw [plus_comm y.1 x.2, plus_comm y.2 x.1]
  exact hn.symm
