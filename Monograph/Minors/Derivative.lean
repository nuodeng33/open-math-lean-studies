module

public import Minors.Integral
import all MatrixCertificates.MultiplicationRank32Coefficients

/-! The integral matrix is exactly the derivative in real monomial
coordinates. All 33 columns are the indicated weight directions. -/
@[expose] public section

namespace MultiplicationBudget.Rank32.Minors
open Chart Polynomial
open scoped Matrix
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem grid_mul_derivative (s : Shape) :
    samplesGrid ℝ * LinearMap.toMatrix' (fderiv ℝ (coordinates s) 0).toLinearMap =
    jac s ℝ := by
  have hgrid : Function.Injective grid.mulVecLin := grid_inj
  let e : R33 ≃L[ℝ] R33 :=
    (LinearEquiv.ofBijective grid.mulVecLin
      ⟨hgrid, LinearMap.injective_iff_surjective.mp hgrid⟩).toContinuousLinearEquiv
  have sample (v : R33) : e (coordinates s v) = samples s v := sample_linear s v
  have back : (fun v => e.symm (samples s v)) = coordinates s := by
    funext v
    rw [← sample, e.symm_apply_apply]
  have hd : HasStrictFDerivAt (samples s) (germD (out s)) 0 :=
    hasStrictFDerivAt_pi'.mpr fun i => (out s i).ok
  have dc := e.symm.hasStrictFDerivAt.comp 0 hd
  rw [back] at dc
  have he : grid.mulVecLin.comp (fderiv ℝ (coordinates s) 0).toLinearMap =
      (germD (out s)).toLinearMap := by
    apply LinearMap.ext
    intro v
    rw [dc.hasFDerivAt.fderiv]
    exact e.apply_symm_apply (germD (out s) v)
  have hh := congrArg LinearMap.toMatrix' he
  rw [LinearMap.toMatrix'_comp,sample_jac] at hh
  simpa only [Matrix.toMatrix'_mulVecLin,grid,samplesGrid] using hh

theorem intJac_is_derivative (s : Shape) :
    LinearMap.toMatrix' (fderiv ℝ (coordinates s) 0).toLinearMap =
      (Int.castRingHom ℝ).mapMatrix (intJac s) := by
  have hg : IsUnit (samplesGrid ℝ) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    apply Matrix.det_vandermonde_ne_zero_iff.mpr
    intro i j he
    change (i.val:ℝ) = (j.val:ℝ) at he
    exact Fin.ext (by exact_mod_cast he)
  exact hg.mul_left_cancel ((grid_mul_derivative s).trans (grid_mul_cast s ℝ).symm)

theorem intJac_mod (s : Shape) : (87 : F) * ((intJac s).det : F) = (jac s F).det := by
  have hh := congrArg Matrix.det (grid_mul_cast s F)
  rw [Matrix.det_mul,grid_determinant,← RingHom.map_det] at hh
  exact hh

end MultiplicationBudget.Rank32.Minors
