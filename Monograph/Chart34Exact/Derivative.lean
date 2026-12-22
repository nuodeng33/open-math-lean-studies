module

public import Chart34Exact.Integral

/-! The integer coefficient matrix represents the strict real derivative in the specified column order. -/

@[expose] public section

namespace MultiplicationBudget.Chart.Exact34
open Polynomial Filter Topology
open scoped Matrix
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000


theorem evaluationGrid_unit : IsUnit (evaluationGrid ℝ) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  apply Matrix.det_vandermonde_ne_zero_iff.mpr
  intro i j h
  change (i.val:ℝ)=(j.val:ℝ) at h
  exact Fin.ext (by exact_mod_cast h)

theorem sampled_derivative : HasStrictFDerivAt sampleMap sampleD 0 :=
  hasStrictFDerivAt_pi'.mpr fun i => (outGerm i).ok

theorem sampled_matrix :
    LinearMap.toMatrix' (fderiv ℝ sampleMap 0).toLinearMap = sampleJac ℝ := by
  rw [sampled_derivative.hasFDerivAt.fderiv]
  exact sampleD_matrix

theorem sample_derivative_factor :
    HasStrictFDerivAt coeff34 (fderiv ℝ coeff34 0) 0 ∧
    evaluationGrid ℝ * LinearMap.toMatrix' (fderiv ℝ coeff34 0).toLinearMap =
      sampleJac ℝ := by
  have inj : Function.Injective (evaluationGrid ℝ).mulVecLin :=
    Matrix.mulVec_injective_of_isUnit evaluationGrid_unit
  let e : R33 ≃L[ℝ] R33 :=
    (LinearEquiv.ofBijective (evaluationGrid ℝ).mulVecLin
      ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
  have eq (v) : e (coeff34 v) = sampleMap v := grid34 v
  have back : (fun v => e.symm (sampleMap v)) = coeff34 := by
    funext v
    rw [← eq,e.symm_apply_apply]
  have dc := e.symm.hasStrictFDerivAt.comp 0 sampled_derivative
  rw [back] at dc
  refine ⟨by rw [dc.hasFDerivAt.fderiv]; exact dc,?_⟩
  have he : (evaluationGrid ℝ).mulVecLin.comp (fderiv ℝ coeff34 0).toLinearMap =
      sampleD.toLinearMap := by
    apply LinearMap.ext
    intro v
    rw [dc.hasFDerivAt.fderiv]
    exact e.apply_symm_apply (sampleD v)
  have hh := congrArg LinearMap.toMatrix' he
  rwa [LinearMap.toMatrix'_comp,sampleD_matrix,Matrix.toMatrix'_mulVecLin] at hh

theorem real_matrix :
    LinearMap.toMatrix' (fderiv ℝ coeff34 0).toLinearMap =
      (Int.castRingHom ℝ).mapMatrix integralJac :=
  evaluationGrid_unit.mul_left_cancel (sample_derivative_factor.2.trans (sample_cast ℝ).symm)

theorem real_det :
    (LinearMap.toMatrix' (fderiv ℝ coeff34 0).toLinearMap).det = (integralJac.det : ℝ) := by
  rw [real_matrix,←RingHom.map_det]
  rfl

theorem sampled_real_det :
    (LinearMap.toMatrix' (fderiv ℝ sampleMap 0).toLinearMap).det =
    ((sampleJac ℤ).det:ℝ) := by
  rw [sampled_matrix,← sampleJac_map (Int.castRingHom ℝ),←RingHom.map_det]
  rfl

end MultiplicationBudget.Chart.Exact34
