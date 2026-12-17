module

public import O5ReluGradientJet
public import O5ReluResonantPhysical

@[expose] public section

/-! The scalar variance jet and the ambient fourth-order polynomial are
the same original coefficient. The polynomial extends the face
formula beyond its sign cell, as required for eigenspace projection. -/
open Filter Set InnerProductSpace
open scoped Topology
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionVariance MAIS.SelectionNonzeroLimit
open MAIS.SelectionFaceOperator MAIS.SelectionFaceTaylor MAIS.SelectionTaylorRemainder

namespace MAIS.O5ResonantTaylor
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]

theorem tableLoss_centered_ray_eq (p : Params I G) (t : ℝ) :
    (tableLoss (t • centeredLogits p)) = logitScaleObjective 0 p.1 p.2.1 p.2.2 t := by
  let Z : Tensor G := rawLogits p
  have hcenter : t • centeredLogits p = centerTensor (t • Z) := by
    rw [map_smul]
    rfl
  rw [hcenter]
  unfold tableLoss logitScaleObjective
  simp only [zero_mul,mul_zero,add_zero]
  congr 1
  funext a b
  change crossEntropy (center ((t • Z) a b)) (a*b) =
    crossEntropy (fun c => t * networkLogits p.1 p.2.1 p.2.2 a b c) (a*b)
  rw [crossEntropy_center]
  rfl

theorem hessian_tableLoss_centered_eq_variance (p : Params I G) :
    (fderiv ℝ (fderiv ℝ (tableLoss : Tensor G → ℝ)) 0 (centeredLogits p)) (centeredLogits p) =
      tableVariance p 0 := by
  let z := centeredLogits p
  let L : Tensor G → ℝ := tableLoss
  let g := fderiv ℝ L
  have hℓ : ContDiff ℝ 3 L := tableLoss_contDiff_three
  have hg : ContDiff ℝ 2 g := hℓ.fderiv_right (by norm_num)
  have hScale (t : ℝ) : HasDerivAt (fun r : ℝ => r • z) z t := by
    simpa using (hasDerivAt_id t).smul_const z
  have hEq : (fun t : ℝ => g (t • z) z) = logitSlope 0 p := by
    funext t
    have hh := ((hℓ.differentiable (by norm_num) (t • z)).hasFDerivAt).comp_hasDerivAt t (hScale t)
    have hd := hh.congr_of_eventuallyEq (.of_forall fun u => (tableLoss_centered_ray_eq p u).symm)
    exact hd.unique (hasDerivAt_logitScale 0 p t)
  have hg0 : HasFDerivAt g (fderiv ℝ g 0) ((0:ℝ) • z) := by
    rw [zero_smul]
    exact (hg.differentiable (by norm_num) 0).hasFDerivAt
  have hJet := (ContinuousLinearMap.apply ℝ ℝ z).hasFDerivAt.comp_hasDerivAt 0
    (hg0.comp_hasDerivAt 0 (hScale 0))
  have hDer : HasDerivAt (fun t : ℝ => g (t • z) z) ((fderiv ℝ g 0 z) z) 0 := hJet
  rw [hEq] at hDer
  exact hDer.unique (hasDerivAt_logitSlope 0 p 0)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem face_quartic_eq_actual_half_variance (b : GateMask I G) (j : E →L[ℝ] Params I G) (x : E)
    (hx : ClosedAt b (j x)) :
    quarticPullback tableLoss (faceBilinear b j) x = tableVariance (j x) 0/2 := by
  unfold quarticPullback
  change ((fderiv ℝ (fderiv ℝ (tableLoss : Tensor G → ℝ)) 0
      (quadratic (centeredBilinear b) (j x))) (quadratic (centeredBilinear b) (j x))) / 2 = _
  rw [show quadratic (centeredBilinear b) (j x) = centeredLogits (j x) from
    centeredBilinear_agrees b (j x) hx]
  rw [hessian_tableLoss_centered_eq_variance]

#print axioms hessian_tableLoss_centered_eq_variance
#print axioms face_quartic_eq_actual_half_variance
end
end MAIS.O5ResonantTaylor
