import natural_numbers
import nat_pairs_represent_same_integer
import plus

open _root_ renaming nat_pairs_represent_same_integer → R

theorem nat_pairs_represent_same_integer_is_transitive { x y z : ℕ × ℕ } : R x y → R y z → R x z := by
  unfold R
  intro h1
  intro h2
  obtain ⟨n1, hn1⟩ := h1 -- choose n for the hypothesis 1 to get hn1
  obtain ⟨n2, hn2⟩ := h2 -- choose n for the hypothesis 2 to get hn2
  -- exists ℕ.zero
  -- rw [plus_zero, plus_zero] -- eliminate zeros in goal
  exists n1 + n2 + y.fst + y.snd
  have h3 : x.fst + z.snd + (n1 + n2 + y.fst + y.snd) = (x.fst + y.snd + n1) + (y.fst + z.snd + n2) := by
    sorry
  have h4 : x.fst + z.snd + (n1 + n2 + y.fst + y.snd) = (x.snd + y.fst + n1) + (y.snd + z.fst + n2) := by
    sorry
