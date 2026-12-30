import KSFinalHdStep
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace KSFinal
namespace HalfDensity

open Finset

open Module
variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    (T : Module.End ℚ E)

noncomputable def kernel_split (k : ℕ) :
    LinearMap.ker (step T ^ (k+1)) ≃ₗ[ℚ]
      LinearMap.ker (T ^ k) × LinearMap.ker (T ^ (k+2)) where
  toFun x :=
    let h := (step_iff T k x.val.1 x.val.2).mp x.property
    (⟨_,h.1⟩,⟨_,h.2⟩)
  map_add' := by
    intro x y
    apply Prod.ext
    · apply Subtype.ext
      simp [smul_add]
      abel
    rfl
  map_smul' := by
    intro a x
    apply Prod.ext
    · apply Subtype.ext
      simp [smul_add,smul_comm a]
    rfl
  invFun y :=
    ⟨(((k+1:ℕ):ℚ)⁻¹ • (y.1.val-T y.2.val),y.2.val),
      (step_iff T k _ _).mpr (by
        rw [smul_inv_smul₀ (by positivity : ((k+1:ℕ):ℚ) ≠ 0),sub_add_cancel]
        exact ⟨y.1.property,y.2.property⟩)⟩
  left_inv := by
    intro x
    apply Subtype.ext
    apply Prod.ext
    · dsimp
      rw [add_sub_cancel_right,inv_smul_smul₀ (by positivity)]
    rfl
  right_inv := by
    intro y
    apply Prod.ext
    · apply Subtype.ext
      dsimp
      rw [smul_inv_smul₀ (by positivity),sub_add_cancel]
    rfl

theorem recurrence [FiniteDimensional ℚ E] (k : ℕ) :
    finrank ℚ (LinearMap.ker (step T ^ (k+1))) =
      finrank ℚ (LinearMap.ker (T ^ k)) +
        finrank ℚ (LinearMap.ker (T ^ (k+2))) :=
  (kernel_split T k).finrank_eq.trans Module.finrank_prod

end HalfDensity
end KSFinal
