import functions

theorem first_inj_if_comp_inj {S T U : Type} (f : S → T) (g : T → U)
: injective (g ∘ f) → injective f
:= by
  intro h a b hab
  apply h
  show g (f a) = g (f b)
  rw [hab]
