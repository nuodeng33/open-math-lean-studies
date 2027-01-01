import AxesPower
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace KSAxes
open Matrix Module
variable {K I J : Type} [Field K] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def Stable (F : Matrix I I K) (W : Submodule K (I → K)) : Prop :=
  ∀ x ∈ W, F *ᵥ x ∈ W

noncomputable def frame (W : Submodule K (I → K)) :
    Matrix I (Fin (finrank K W)) K :=
  LinearMap.toMatrix' (W.subtype.comp (Module.finBasis K W).equivFun.symm.toLinearMap)

omit [DecidableEq I] in
theorem frameInj (W : Submodule K (I → K)) : Function.Injective (frame W).mulVec := by
  intro x y e
  simp only [frame, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at e
  exact (Module.finBasis K W).equivFun.symm.injective (W.subtype_injective e)

omit [DecidableEq I] in
theorem represent (F : Matrix I I K) (W : Submodule K (I → K)) (h : Stable F W) :
    Preserves F (frame W) := by
  let b := (Module.finBasis K W).equivFun
  let v : W →ₗ[K] W := F.mulVecLin.restrict (fun {x} hx => h x hx)
  refine ⟨(b.toLinearMap.comp (v.comp b.symm.toLinearMap)).toMatrix', ?_⟩
  apply Matrix.mulVecLin_injective
  apply LinearMap.ext
  intro x
  simp only [frame, Matrix.mulVecLin_apply, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  change _ = W.subtype (b.symm (b _))
  rw [b.symm_apply_apply]
  rfl

omit [DecidableEq J] in
theorem kernelDim (Q : Matrix I I K) (L : Matrix I J K)
    (hq : Q.det ≠ 0) (hi : Function.Injective L.mulVec) :
    Fintype.card J + finrank K (LinearMap.ker (Lᵀ * Q).mulVecLin) = Fintype.card I := by
  have h := (Lᵀ * Q).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin, rank_mul_eq_left_of_det_ne_zero _ _ hq, rank_transpose,
    ← finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hi, Module.finrank_pi,
    Module.finrank_pi] at h
  exact h

end KSAxes
