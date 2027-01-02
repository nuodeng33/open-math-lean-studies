import DivisorProbeLattice

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {U B : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup B] [Module ℚ B] (r : U →ₗ[ℚ] B) (l : U →ₗ[ℚ] ℚ)

theorem well_defined (h : LinearMap.ker r ≤ LinearMap.ker l) :
    ∃ f : LinearMap.range r → ℚ, ∀ x : U, f (r.rangeRestrict x) = l x := by
  choose s hs using lift_values r
  exact ⟨fun b => l (s b), fun x => same_boundary r l h (hs (r.rangeRestrict x))⟩

end DivisorProbe
