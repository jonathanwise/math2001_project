import succ_reflects_le
import succ_inj

theorem succ_reflects_lt {m n : ℕ}
: m.succ < n.succ → m < n := by
  intro msltns
  unfold lt
  unfold lt at msltns
  apply And.intro
  case left =>
    obtain ⟨mslens, nmsens⟩ := msltns
    exact succ_reflects_le mslens
  case right =>
    obtain ⟨mslens, nmsens⟩ := msltns
    intro h
    apply nmsens
    rewrite [h]
    rfl
