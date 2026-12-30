import KSFinalHdGrowth

namespace KSFinal
namespace HalfDensity

open Finset

open Module
variable {E F : Type*} [AddCommGroup E] [Module ℚ E]
    [AddCommGroup F] [Module ℚ F]

theorem same_kernel (A : E →ₗ[ℚ] E) (B : F →ₗ[ℚ] F) (l : E ≃ₗ[ℚ] F)
    (h : ∀ x, l (A x) = B (l x)) :
    finrank ℚ (LinearMap.ker A) = finrank ℚ (LinearMap.ker B) := by
  have e : (LinearMap.ker A).map l.toLinearMap = LinearMap.ker B := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      change B (l x) = 0
      rw [← h,LinearMap.mem_ker.mp hx,map_zero]
    intro hz
    refine ⟨l.symm z,?_,l.apply_symm_apply z⟩
    change A (l.symm z) = 0
    apply l.injective
    rw [h,l.apply_symm_apply,map_zero,LinearMap.mem_ker.mp hz]
  rw [← e,LinearEquiv.finrank_map_eq]

theorem power_conj (A : Module.End ℚ E) (B : Module.End ℚ F) (l : E ≃ₗ[ℚ] F)
    (h : ∀ x, l (A x) = B (l x)) (k : ℕ) (x : E) :
    l ((A^k) x) = (B^k) (l x) := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ k ih => rw [pow_succ',pow_succ' B,mul_apply_eq_comp,mul_apply_eq_comp,h,ih]

theorem move (A : Module.End ℚ E) (B : Module.End ℚ F) (l : E ≃ₗ[ℚ] F)
    (h : ∀ x, l (A x) = B (l x)) {n a : ℕ} (p : Profile B n a) :
    Profile A n a := by
  intro k
  rw [same_kernel _ _ l (power_conj A B l h (k+1)),same_kernel _ _ l (power_conj A B l h k)]
  exact p k

end HalfDensity
end KSFinal
