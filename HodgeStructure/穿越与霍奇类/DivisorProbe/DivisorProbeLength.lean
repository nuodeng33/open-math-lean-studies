import DivisorProbeIndependent

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {U V : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] (b : U ≃ₗ[ℚ] Module.Dual ℚ V)
    {Z : Set V}

theorem basis_card [FiniteDimensional ℚ V] {B : Set V} (t : Basis B ℚ V) :
    B.Finite ∧ B.ncard = finrank ℚ V := by
  have : Finite B := t.linearIndependent.finite
  let := Fintype.ofFinite B
  exact ⟨Set.toFinite B,by rw [Set.ncard_def,Set.encard_eq_coe_toFinset_card,finrank_eq_card_basis t];simp;rfl⟩

end DivisorProbe
