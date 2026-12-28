module

public import StructureCompetition.BinaryMode.Frames
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Coordinate-free row stacking and reduction along a prescribed unit vector. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

open scoped InnerProductSpace
variable {m n r : ℕ}

def pullRight (T : Tensor m n) (L : Vec r →ₗ[ℝ] Vec n) : Tensor m r :=
  (T.toLinearMap.comp (TensorProduct.map (LinearMap.id : Vec 2 →ₗ[ℝ] Vec 2) L)).toContinuousLinearMap

theorem pullRight_apply (T : Tensor m n) (L : Vec r →ₗ[ℝ] Vec n) (x : Vec 2) (y : Vec r) :
    pullRight T L (x ⊗ₜ[ℝ] y)=T (x ⊗ₜ[ℝ] L y) := rfl

section Stacking
variable {D E F : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def stack (A : D →L[ℝ] E) (B : D →L[ℝ] F) :
    D →L[ℝ] Vec (finrank ℝ E + finrank ℝ F) :=
  let e : Pair E F ≃ₗᵢ[ℝ] Vec (finrank ℝ E + finrank ℝ F) :=
    isoOfDim (by rw [dim_pair,finrank_vec])
  let P := (WithLp.linearEquiv 2 ℝ (E × F)).symm.toLinearMap.comp
    (A.toLinearMap.prod B.toLinearMap)
  (e.toLinearEquiv.toLinearMap.comp P).toContinuousLinearMap

theorem stack_sq (A : D →L[ℝ] E) (B : D →L[ℝ] F) (x : D) :
    ‖stack A B x‖^2=‖A x‖^2+‖B x‖^2 := by
  let e : Pair E F ≃ₗᵢ[ℝ] Vec (finrank ℝ E + finrank ℝ F) :=
    isoOfDim (by rw [dim_pair,finrank_vec])
  change ‖e (WithLp.toLp 2 (A x,B x))‖^2=_
  rw [LinearIsometryEquiv.norm_map,WithLp.prod_norm_sq_eq_of_L2]
  rfl
end Stacking

theorem split_axis {v : Vec (n+1)} (hv : ‖v‖=1) :
    ∃ (i : Vec n →ₗᵢ[ℝ] Vec (n+1)) (p : Vec (n+1) →ₗ[ℝ] Vec n),
      ∀ y, i (p y) = y-⟪v,y⟫ • v := by
  let S := (ℝ ∙ v)ᗮ
  have hne : v≠0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  let _ : Fact (finrank ℝ (Vec (n+1)) = n+1) := ⟨finrank_vec _⟩
  have hd : finrank ℝ S = n := Submodule.finrank_orthogonal_span_singleton hne
  let e : Vec n ≃ₗᵢ[ℝ] S := isoOfDim ((finrank_vec n).trans hd.symm)
  refine ⟨S.subtypeₗᵢ.comp e.toLinearIsometry,
    e.symm.toLinearEquiv.toLinearMap.comp S.orthogonalProjectionOnto.toLinearMap,fun y => ?_⟩
  change (e (e.symm (S.orthogonalProjectionOnto y)) : Vec (n+1)) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  change (ℝ ∙ v)ᗮ.starProjection y = _
  rw [Submodule.starProjection_orthogonal_val,Submodule.starProjection_unit_singleton ℝ hv]

end
end StructureCompetition.BinaryMode
