import O50Signs
import Mathlib.Probability.Distributions.Gamma
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # O50: identify the square law with Mathlib's shape-rate Gamma
The substitution on x > 0 uses the true Jacobian 2x. The other half
of the normal law is accounted for by reflection. -/

open ProbabilityTheory MeasureTheory Set Filter Real
open scoped ENNReal NNReal
namespace O50
noncomputable section

def halfGamma := gammaMeasure (1/2) (1/2)

instance : IsProbabilityMeasure halfGamma :=
  isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)

private theorem jac (x : ℝ) (hx : 0 < x) :
    ENNReal.ofReal |2*x| * gammaPDF (1/2) (1/2) (x^2) = 2 * gaussianPDF 0 1 x := by
  have h : (x^2) ^ ((1/2:ℝ)-1) = x⁻¹ := by
    rw [show (1/2:ℝ)-1 = -(1/2 : ℝ) by norm_num, Real.rpow_neg (sq_nonneg x),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq hx.le]
  rw [gammaPDF_of_nonneg (sq_nonneg x), h, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow,
    Real.sqrt_div (by norm_num), Real.sqrt_one, abs_of_pos (by positivity), gaussianPDF,
    ← ENNReal.ofReal_mul (by positivity)]
  have hpdf : ENNReal.ofReal ((2:ℝ) * gaussianPDFReal 0 1 x) =
      2 * ENNReal.ofReal (gaussianPDFReal 0 1 x) := by
    rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
  rw [← hpdf]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  rw [show -((1/2:ℝ)*x^2) = -(x^2)/2 by ring]
  field_simp

theorem normal_square :
    (gauss 1).map (fun x : ℝ => x^2) = halfGamma := by
  ext B hB
  let f (x : ℝ) := x^2
  let A := f ⁻¹' B ∩ Ioi (0:ℝ)
  have ha : MeasurableSet A := (hB.preimage (show Measurable f by unfold f; fun_prop)).inter
    measurableSet_Ioi
  have he : f '' A = B ∩ Ioi 0 := by
    ext y
    constructor
    · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
      exact ⟨hx, sq_pos_of_pos (show 0 < x from hx')⟩
    · rintro ⟨h,h'⟩
      have e : f (√y) = y := Real.sq_sqrt (le_of_lt h')
      exact ⟨√y,⟨show f (√y) ∈ B from e.symm ▸ h, Real.sqrt_pos.mpr h'⟩,e⟩
  have hi : InjOn f A := by
    intro x hx y hy heq
    have h1 : 0 < x := hx.2
    have h2 : 0 < y := hy.2
    change x^2 = y^2 at heq
    nlinarith
  have hd (x : ℝ) (_ : x ∈ A) : HasDerivWithinAt f (2*x) A x := by
    exact (by simpa using hasDerivAt_pow 2 x : HasDerivAt f (2*x) x).hasDerivWithinAt
  have hnull : ∫⁻ t in B \ Ioi (0:ℝ), gammaPDF (1/2) (1/2) t = 0 := by
    rw [setLIntegral_congr_fun (g:=fun _ => 0) (hB.diff measurableSet_Ioi) _, lintegral_zero]
    intro t ht
    rcases (not_lt.mp (show ¬ 0 < t from ht.2)).eq_or_lt with rfl|h
    · norm_num [gammaPDF_eq, Real.zero_rpow]
    · exact gammaPDF_of_neg h
  have hs : gauss 1 (f ⁻¹' B) = 2 * gauss 1 A := by
    have h := (square_factor (σ:=1) zero_lt_one).eval (by fun_prop) hB
    change gauss 1 A = (2:ℝ≥0∞)⁻¹ * gauss 1 (f ⁻¹' B) at h
    rw [h, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hn : gauss 1 = gaussianReal 0 1 := by
    unfold gauss
    congr 1
    ext; norm_num
  rw [Measure.map_apply (by fun_prop) hB, hs, hn, gaussianReal_apply 0 one_ne_zero A,
    halfGamma, gammaMeasure, withDensity_apply _ hB, ← lintegral_inter_add_diff _ B measurableSet_Ioi,
    hnull, add_zero, ← he, lintegral_image_eq_lintegral_abs_deriv_mul ha hd hi,
    ← lintegral_const_mul _ (measurable_gaussianPDF _ _)]
  exact setLIntegral_congr_fun ha (fun x hx => (jac x hx.2).symm)

end
end O50

#print axioms O50.normal_square
