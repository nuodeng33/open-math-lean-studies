import DivisorProbeDegree

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {U V : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] (b : U ≃ₗ[ℚ] Module.Dual ℚ V)
    {Z : Set V}

theorem common_detector [FiniteDimensional ℚ V] (Z : Set V) :
    ∃ B ⊆ Z, B.Finite ∧ ∀ u : U, (∃ z ∈ Z, b u z ≠ 0) ↔ ∃ c : Chart b B ℚ, c.read u ≠ 0 := by
  obtain ⟨B,hB,hs,hi⟩ := exists_linearIndependent ℚ Z
  have : Finite B := hi.finite
  exact ⟨B,hB,Set.toFinite B,fun u => (pencil_iff b).symm.trans (same_tests b hs u)⟩

end DivisorProbe
