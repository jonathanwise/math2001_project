import natural_numbers
import nat_pairs_represent_same_integer2
import plus_comm

open _root_ renaming nat_pairs_represent_same_integer2 → R

theorem nat_pairs_represent_same_integer2_is_symmetric { x y : ℕ × ℕ } : R x y → R y x := by
  unfold R
  intro h
  conv => lhs ; apply plus_comm
  conv => rhs ; apply plus_comm
  apply Eq.symm
  exact h
