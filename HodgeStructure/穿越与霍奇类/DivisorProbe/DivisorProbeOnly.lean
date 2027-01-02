import DivisorProbeExtend

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {U B : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup B] [Module ℚ B] (r : U →ₗ[ℚ] B) (l : U →ₗ[ℚ] ℚ)

theorem factors (h : LinearMap.ker r ≤ LinearMap.ker l) :
    ∃ f : LinearMap.range r →ₗ[ℚ] ℚ, l = f.comp r.rangeRestrict := by
  obtain ⟨f,hf⟩ := well_defined r l h
  have h₀ : Function.Surjective r.rangeRestrict := by
    intro y
    obtain ⟨x,hx⟩ := lift_values r y
    exact ⟨x, Subtype.ext hx⟩
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ },?_⟩
  · intro x y
    obtain ⟨u,rfl⟩ := h₀ x
    obtain ⟨v,rfl⟩ := h₀ y
    rw [← map_add,hf,hf,hf,map_add]
  · intro c x
    obtain ⟨u,rfl⟩ := h₀ x
    rw [← map_smul,hf,hf,map_smul]
    rfl
  · exact LinearMap.ext fun x => (hf x).symm

end DivisorProbe
