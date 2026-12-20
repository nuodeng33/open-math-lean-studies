module
public import GaussianRow
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
@[expose] public section

/-! Integrate after a measurable family of positive dilations in the first
factor. The second variable may be exceptional on a null set. Includes
the literal scalar/product Gaussian densities used in the supplement. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

theorem rescale {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace α] {μ : Measure E} [μ.IsAddHaarMeasure] [SFinite μ]
    {ν : Measure α} [SFinite ν] {f : E × α → ℝ} {r : α → ℝ}
    (hf : Integrable f (μ.prod ν)) (hm : Measurable f)
    (hr : Measurable r) (hp : ∀ᵐ y ∂ν, 0 < r y) :
    (∫ q, f q ∂μ.prod ν) =
    ∫ x, ∫ y, r y ^ Module.finrank ℝ E * f (r y • x,y) ∂ν ∂μ := by
  let d := Module.finrank ℝ E
  let g (q : E × α) := r q.2 ^ d * f (r q.2 • q.1,q.2)
  have hg : Measurable g := by unfold g; fun_prop
  have hd (y : α) (hy : 0 < r y) (b : E → ℝ) :
      (∫ x, r y ^ d * b (r y • x) ∂μ) = ∫ x, b x ∂μ := by
    rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg μ b _ (hR := hy.le),
      smul_eq_mul,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero d hy.ne'),one_mul]
  have hi : Integrable g (μ.prod ν) := by
    apply (integrable_prod_iff' hg.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hf.prod_left_ae,hp] with y h hy
      exact (h.comp_smul hy.ne').const_mul (r y ^ d)
    · apply hf.integral_norm_prod_right.congr
      filter_upwards [hp] with y hy
      simp only [g,norm_mul,Real.norm_of_nonneg (pow_nonneg hy.le d)]
      exact (hd y hy (fun x => ‖f (x,y)‖)).symm
  rw [← integral_prod g hi, integral_prod_symm _ hf, integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards [hp] with y hy
  exact (hd y hy (fun x => f (x,y))).symm

variable {v : ℝ≥0}

def p3 (v : ℝ≥0) (u : Hidden) : ℝ := gaussianPDFReal 0 v u.1 *
  (gaussianPDFReal 0 v u.2.1 * gaussianPDFReal 0 v u.2.2)

def p4 (v : ℝ≥0) (q : Row) : ℝ := gaussianPDFReal 0 v q.1 * p3 v q.2

@[fun_prop] theorem p3_m (v : ℝ≥0) : Measurable (p3 v) := by unfold p3; fun_prop
@[fun_prop] theorem p4_m (v : ℝ≥0) : Measurable (p4 v) := by unfold p4; fun_prop

theorem p3_nn (v : ℝ≥0) (u : Hidden) : 0 ≤ p3 v u :=
  mul_nonneg (gaussianPDFReal_nonneg _ _ _)
    (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))

theorem p4_nn (v : ℝ≥0) (q : Row) : 0 ≤ p4 v q :=
  mul_nonneg (gaussianPDFReal_nonneg _ _ _) (p3_nn _ _)

theorem p3_integrable (v : ℝ≥0) : Integrable (p3 v) volume :=
  (integrable_gaussianPDFReal 0 v).mul_prod
    ((integrable_gaussianPDFReal 0 v).mul_prod (integrable_gaussianPDFReal 0 v))

theorem p4_integrable (v : ℝ≥0) : Integrable (p4 v) volume :=
  (integrable_gaussianPDFReal 0 v).mul_prod (p3_integrable v)

theorem law3 (hv : v ≠ 0) :
    hiddenLaw v = volume.withDensity (fun u => ENNReal.ofReal (p3 v u)) := by
  unfold hiddenLaw γ
  rw [gaussianReal_of_var_ne_zero _ hv,prod_withDensity (measurable_gaussianPDF _ _)
    (measurable_gaussianPDF _ _),prod_withDensity (measurable_gaussianPDF _ _) (by fun_prop)]
  apply congrArg ((volume : Measure Hidden).withDensity)
  funext u
  simp only [p3,gaussianPDF, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]

theorem law4 (hv : v ≠ 0) :
    rowLaw v = volume.withDensity (fun q => ENNReal.ofReal (p4 v q)) := by
  unfold rowLaw γ
  rw [law3 hv,gaussianReal_of_var_ne_zero _ hv,prod_withDensity
    (measurable_gaussianPDF _ _) (by fun_prop)]
  apply congrArg ((volume : Measure Row).withDensity)
  funext q
  simp only [p4,gaussianPDF, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]

theorem mass3 (hv : v ≠ 0) {F : Set Hidden} (hm : MeasurableSet F) :
    (hiddenLaw v).real F = ∫ u, F.indicator (p3 v) u := by
  rw [law3 hv, measureReal_def,withDensity_apply _ hm, integral_indicator hm,
    ← ofReal_integral_eq_lintegral_ofReal (p3_integrable v).integrableOn
      (ae_of_all _ (p3_nn v)), ENNReal.toReal_ofReal (integral_nonneg (p3_nn v))]

theorem mass4 (hv : v ≠ 0) {F : Set Row} (hm : MeasurableSet F) :
    (rowLaw v).real F = ∫ q, F.indicator (p4 v) q := by
  rw [law4 hv, measureReal_def,withDensity_apply _ hm, integral_indicator hm,
    ← ofReal_integral_eq_lintegral_ofReal (p4_integrable v).integrableOn
      (ae_of_all _ (p4_nn v)), ENNReal.toReal_ofReal (integral_nonneg (p4_nn v))]

#print axioms rescale
#print axioms mass4
end MAIS.CoinLine.Mixed.Geometry
