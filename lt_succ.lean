import natural_numbers
import ne_succ

theorem lt_succ (n : ℕ)
: n < n.succ := by
  unfold lt
  apply And.intro
  case left =>
    unfold le
    apply Exists.intro 1
    rfl
  case right =>
<<<<<<< HEAD
    exact ne_succ n

=======
    intro nEns
    cases nEns
>>>>>>> dbcd00f977126c14e024b5f3f7f8ac58e845f7e1
