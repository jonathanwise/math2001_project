import plus_succ
import succ_inj

theorem succ_reflects_le {m n : ℕ}
: m.succ ≤ n.succ → m ≤ n := by
  intro h
  apply Exists.elim h
  intro k hk
  rw [plus_succ] at hk
  apply Exists.intro k
  exact succ_inj hk
