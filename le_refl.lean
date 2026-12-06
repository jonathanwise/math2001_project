import natural_numbers
import zero_plus

theorem le_refl ( n : ℕ ) : n ≤ n := by
  unfold le
  apply Exists.intro 0
  exact zero_plus n
