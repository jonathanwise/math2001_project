
import plus_succ
import succ_inj

theorem succ_reflects_le {m n : ℕ}
    : m.succ ≤ n.succ → m ≤ n := by
  intro h
  unfold le at h
  cases h with
  | intro k hk =>
      unfold le
      apply Exists.intro k
      rewrite [plus_succ] at hk
      apply succ_inj
      exact hk
