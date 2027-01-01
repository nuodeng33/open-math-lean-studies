import MiddleReturnApply
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace MiddleReturn

variable {R T K : Type*} [Field K] [Ring R] [Ring T] [Algebra K R] [Algebra K T]
    [FiniteDimensional K T] (φ : R →ₐ[K] T)

theorem in_range {a : R} (h : IsUnit (φ a)) :
    ∃ b, φ (b * a) = 1 ∧ φ (a * b) = 1 := by
  let u : φ.range := ⟨φ a, a, rfl⟩
  let L : φ.range →ₗ[K] φ.range := LinearMap.mulLeft K u
  have hi : Function.Injective L := by
    intro x y he
    apply Subtype.ext
    exact h.mul_right_inj.mp (congrArg Subtype.val he)
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective hi (1 : φ.range)
  obtain ⟨b,hb⟩ := v.property
  change φ b = (v : T) at hb
  have hv' : φ a * (v : T) = 1 := congrArg Subtype.val hv
  refine ⟨b,?_,?_⟩
  · rw [map_mul,hb]
    apply h.mul_right_inj.mp
    rw [← mul_assoc, hv', one_mul, mul_one]
  · rw [map_mul,hb]
    exact hv'

end MiddleReturn
