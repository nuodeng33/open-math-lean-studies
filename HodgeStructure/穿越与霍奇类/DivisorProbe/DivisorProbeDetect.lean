import DivisorProbeFirst

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {I A X Y : Type*} [AddCommGroup A]
    (tag : X → I) (r : X → Y) (u : X → A)

theorem take_back (f : I → A) (v : Y → A)
    (hv : ∀ x, u x = f (tag x) + v (r x)) :
    ∀ i a, Walk (markEdge tag r u) i i a → a = 0 := by
  apply no_period.mp
  refine ⟨f,?_⟩
  rintro _ _ _ ⟨x,y,rfl,rfl,h,rfl⟩
  rw [hv x,hv y,h]
  abel

end DivisorProbe
