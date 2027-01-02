import DivisorProbeLength

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {U V : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] (b : U ≃ₗ[ℚ] Module.Dual ℚ V)
    {Z : Set V}

theorem finite_choice [FiniteDimensional ℚ V]
    (h : ∀ u : U, u ≠ 0 → ∃ T : Type, ∃ (_ : AddCommGroup T) (_ : Module ℚ T),
      ∃ g : Chart b Z T, g.read u ≠ 0) :
    ∃ S : Set V, S ⊆ Z ∧ S.Finite ∧ S.ncard = finrank ℚ V ∧
      ∀ u : U, u ≠ 0 → ∃ g : Chart b S ℚ, g.read u ≠ 0 := by
  have hs : span ℚ Z = ⊤ := by
    apply (full_iff b).mp
    intro u hu
    obtain ⟨T,X,Y,g,hg⟩ := h u hu
    exact any_to_pencil b g hg
  obtain ⟨B,hB,t,he⟩ := choose_basis hs
  obtain ⟨hfin,hlen⟩ := basis_card t
  exact ⟨B,hB,hfin,hlen,(full_iff b).mpr (basis_top t he)⟩

end DivisorProbe
