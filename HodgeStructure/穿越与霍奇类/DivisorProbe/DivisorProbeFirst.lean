import DivisorProbeCut

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {I A X Y : Type*} [AddCommGroup A]
    (tag : X → I) (r : X → Y) (u : X → A)

theorem take_down (hs : Function.Surjective r)
    (hz : ∀ i a, Walk (markEdge tag r u) i i a → a = 0) :
    ∃ f : I → A, ∃ v : Y → A, ∀ x, u x = f (tag x) + v (r x) := by
  obtain ⟨f,hf⟩ := integrate_walk hz
  choose s he using hs
  refine ⟨f,fun y => u (s y) - f (tag (s y)),?_⟩
  intro x
  exact sub_eq_iff_eq_add'.mp (compatible_values tag r u hf x (s (r x)) (he _).symm)

end DivisorProbe
