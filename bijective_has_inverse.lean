import functions
import surjective_has_right_inverse

theorem bijective_has_inverse { S T : Type } { f : S → T }
: ( bijective f ) → ∃ (g : T → S), g ∘ f = id ∧ f ∘ g = id
:= by
  intro h
  unfold bijective at h
  cases h with
  | intro hinj hsurj =>
    have h1 := surjective_has_right_inverse hsurj
    cases h1 with
    | intro g hg =>
      apply Exists.intro g
      constructor
      · funext x
        unfold compose
        unfold id
        unfold injective at hinj
        apply hinj
        have h2 := congrFun hg (f x)
        unfold compose at h2
        unfold id at h2
        exact h2
      · exact hg
