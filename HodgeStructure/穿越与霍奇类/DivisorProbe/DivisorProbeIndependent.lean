import DivisorProbeDual

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {U V : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] (b : U ≃ₗ[ℚ] Module.Dual ℚ V)
    {Z : Set V}

theorem choose_basis (h : span ℚ Z = ⊤) :
    ∃ B : Set V, B ⊆ Z ∧ ∃ t : Basis B ℚ V, ∀ z, t z = z.val := by
  obtain ⟨B,hB,hs,hl⟩ := exists_linearIndependent ℚ Z
  have h₀ : Set.range ((↑) : B → V) = B := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property
    · exact fun hz => ⟨⟨z,hz⟩,rfl⟩
  have t : ⊤ ≤ span ℚ (Set.range ((↑) : B → V)) := by rw [h₀,hs,h]
  exact ⟨B,hB,Basis.mk hl t,Basis.mk_apply hl t⟩

theorem basis_top {B : Set V} (t : Basis B ℚ V) (he : ∀ z, t z = z.val) :
    span ℚ B = ⊤ := by
  have r : Set.range t = B := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      rw [he]
      exact x.property
    · exact fun hz => ⟨⟨z,hz⟩,he _⟩
  exact r ▸ t.span_eq

end DivisorProbe
