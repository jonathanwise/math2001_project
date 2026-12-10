import plus_succ

theorem le_then_succ_le {m n : ℕ}
: m ≤ n → m.succ ≤ n.succ := by
  intro h
  unfold le at h
  unfold le
  cases h with
  | intro k hk =>
    apply Exists.intro k
    rw [plus_succ, hk]
