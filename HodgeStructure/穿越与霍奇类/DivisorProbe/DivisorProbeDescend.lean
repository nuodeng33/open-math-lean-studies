import DivisorProbeDetect

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {I A X Y : Type*} [AddCommGroup A]
    (tag : X → I) (r : X → Y) (u : X → A)

theorem descent_iff (hs : Function.Surjective r) :
    (∃ f : I → A, ∃ v : Y → A, ∀ x, u x = f (tag x) + v (r x)) ↔
      ∀ i a, Walk (markEdge tag r u) i i a → a = 0 := by
  refine ⟨?_,take_down tag r u hs⟩
  rintro ⟨f,v,h⟩
  exact take_back tag r u f v h

end DivisorProbe
