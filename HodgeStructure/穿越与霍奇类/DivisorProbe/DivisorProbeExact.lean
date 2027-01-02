import DivisorProbeOnly

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {U B : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup B] [Module ℚ B] (r : U →ₗ[ℚ] B) (l : U →ₗ[ℚ] ℚ)

theorem factors_iff :
    (∃ f : LinearMap.range r →ₗ[ℚ] ℚ, l = f.comp r.rangeRestrict) ↔
      LinearMap.ker r ≤ LinearMap.ker l := by
  refine ⟨?_,factors r l⟩
  rintro ⟨f,rfl⟩ x hx
  have h : r.rangeRestrict x = 0 := Subtype.ext (LinearMap.mem_ker.mp hx)
  rw [LinearMap.mem_ker,LinearMap.comp_apply,h,map_zero]

theorem failure_iff :
    (¬ ∃ f : LinearMap.range r →ₗ[ℚ] ℚ, l = f.comp r.rangeRestrict) ↔
      ∃ x, r x = 0 ∧ l x ≠ 0 := by
  rw [factors_iff]
  constructor
  · intro h
    by_contra! hh
    exact h (fun x hx => LinearMap.mem_ker.mpr (hh x (LinearMap.mem_ker.mp hx)))
  · rintro ⟨x,hx,n⟩ h
    exact n (LinearMap.mem_ker.mp (h (LinearMap.mem_ker.mpr hx)))

end DivisorProbe
