module
public import Dominance
@[expose] public section

/-! Signed ratio of two iid real centered Gaussians. Both variances here
are v>0; the zero-denominator direction is negligible. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

variable {v : ℝ≥0}

theorem signed_rescale {f : ℝ × ℝ → ℝ} (hf : Integrable f) (hm : Measurable f) :
    (∫ q, f q) = ∫ x : ℝ, ∫ y : ℝ, |y| * f (y*x,y) := by
  let g (q : ℝ × ℝ) := |q.2| * f (q.2*q.1,q.2)
  have hg : Measurable g := by unfold g; fun_prop
  have hp : ∀ᵐ y : ℝ, y ≠ 0 := by rw [ae_iff];simp
  have hd (y : ℝ) (hy : y ≠ 0) (b : ℝ → ℝ) :
      (∫ x, |y| * b (y*x)) = ∫ x, b x := by
    rw [integral_const_mul,Measure.integral_comp_mul_left b y,
      smul_eq_mul,← mul_assoc,abs_inv,mul_inv_cancel₀ (abs_ne_zero.mpr hy),one_mul]
  change Integrable f ((volume : Measure ℝ).prod volume) at hf
  have hi : Integrable g ((volume : Measure ℝ).prod volume) := by
    apply (integrable_prod_iff' hg.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hf.prod_left_ae,hp] with y h hy
      exact (h.comp_smul hy).const_mul |y|
    · apply hf.integral_norm_prod_right.congr
      filter_upwards [hp] with y hy
      simp only [g,norm_mul,Real.norm_of_nonneg (abs_nonneg y)]
      exact (hd y hy (fun x => ‖f (x,y)‖)).symm
  change (∫ q, f q ∂(volume : Measure ℝ).prod volume) = _
  rw [← integral_prod g hi, integral_prod_symm _ hf, integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards [hp] with y hy
  exact (hd y hy (fun x => f (x,y))).symm

def p2 (v : ℝ≥0) (q : ℝ × ℝ) := gaussianPDFReal 0 v q.1 * gaussianPDFReal 0 v q.2

def xy (J : Set ℝ) := {q : ℝ × ℝ | q.1/q.2 ∈ J}
def center2 (v : ℝ≥0) (y : ℝ) := |y| * p2 v (0,y)

theorem mass2 (hv : v ≠ 0) {F : Set (ℝ × ℝ)} (hm : MeasurableSet F) :
    ((γ v).prod (γ v)).real F = ∫ u, F.indicator (p2 v) u := by
  have h : (γ v).prod (γ v) = volume.withDensity (fun q => ENNReal.ofReal (p2 v q)) := by
    unfold γ
    rw [gaussianReal_of_var_ne_zero _ hv,prod_withDensity (measurable_gaussianPDF _ _)
      (measurable_gaussianPDF _ _)]
    apply congrArg ((volume : Measure (ℝ × ℝ)).withDensity)
    funext q
    simp only [p2,gaussianPDF, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  have hi : Integrable (p2 v) := (integrable_gaussianPDFReal 0 v).mul_prod
    (integrable_gaussianPDFReal 0 v)
  have hn : ∀ q, 0 ≤ p2 v q := fun _ =>
    mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
  rw [h,measureReal_def,withDensity_apply _ hm,integral_indicator hm,
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ hn),
    ENNReal.toReal_ofReal (integral_nonneg hn)]

theorem plane_inner (v : ℝ≥0) (J : Set ℝ) (x : ℝ) :
    (∫ y : ℝ, |y| * (xy J).indicator (p2 v) (y*x,y)) =
      J.indicator (fun z => (1+z^2)⁻¹) x * ∫ y, center2 v y := by
  have hp : ∀ᵐ y : ℝ, y ≠ 0 := by rw [ae_iff];simp
  by_cases hx : x ∈ J
  · let c := √(1+x^2)
    have hc : 0 < c := by unfold c; positivity
    have h : c^2 = 1+x^2 := Real.sq_sqrt (by positivity)
    rw [indicator_of_mem hx]
    have hv' (y : ℝ) : p2 v (y*x,y) = p2 v (0,c*y) := by
      simp only [p2,gaussianPDFReal,sub_zero]
      rw [mul_mul_mul_comm,mul_mul_mul_comm (√(2 * π * v))⁻¹ _ (√(2 * π * v))⁻¹,
        ←exp_add,←exp_add]
      congr 2
      rw [mul_pow,mul_pow,h]
      ring
    calc
      _ = ∫ y : ℝ, c⁻¹ * center2 v (c*y) := by
        apply integral_congr_ae
        filter_upwards [hp] with y hy
        have hr : (y*x,y) ∈ xy J := by change y*x/y ∈ J; rwa [mul_div_cancel_left₀ _ hy]
        rw [indicator_of_mem hr,center2,abs_mul,abs_of_pos hc,hv']
        field_simp
      _ = _ := by
        rw [integral_const_mul, Measure.integral_comp_mul_left,smul_eq_mul,abs_of_pos
          (inv_pos.mpr hc),←mul_assoc,←mul_inv,←sq,h]
  · rw [indicator_of_notMem hx,zero_mul]
    apply integral_eq_zero_of_ae
    filter_upwards [hp] with y hy
    have hr : (y*x,y) ∉ xy J := by change y*x/y ∉ J; rwa [mul_div_cancel_left₀ _ hy]
    rw [indicator_of_notMem hr,mul_zero]
    rfl

theorem plane_law (hv : v ≠ 0) {J : Set ℝ} (hj : MeasurableSet J) :
    ((γ v).prod (γ v)).real (xy J) = (∫ x in J, (1+x^2)⁻¹) / π := by
  have h (I : Set ℝ) (hI : MeasurableSet I) :
      ((γ v).prod (γ v)).real (xy I) = (∫ x in I, (1+x^2)⁻¹) * ∫ y, center2 v y := by
    have hm : MeasurableSet (xy I) := hI.preimage (measurable_fst.div measurable_snd)
    have hi : Integrable (p2 v) := (integrable_gaussianPDFReal 0 v).mul_prod
      (integrable_gaussianPDFReal 0 v)
    have hp : Measurable (p2 v) := by unfold p2;fun_prop
    rw [mass2 hv hm,signed_rescale (hi.indicator hm) (hp.indicator hm)]
    simp only [plane_inner v I]
    rw [integral_mul_const,integral_indicator hI]
  have h0 := h univ MeasurableSet.univ
  rw [show xy univ = univ by ext; simp [xy],probReal_univ,
    setIntegral_univ,integral_univ_inv_one_add_sq] at h0
  rw [h J hj,eq_div_iff Real.pi_pos.ne']
  linear_combination -(∫ x in J, (1+x^2)⁻¹) * h0

theorem plane_interval (hv : v ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    ((γ v).prod (γ v)).real (xy (Ioo (-s) 0)) = arctan s / π := by
  rw [plane_law hv measurableSet_Ioo,←integral_Ioc_eq_integral_Ioo,
    ←intervalIntegral.integral_of_le (neg_nonpos.mpr hs),integral_inv_one_add_sq,
    arctan_zero,arctan_neg]
  ring

#print axioms plane_interval
end MAIS.CoinLine.Mixed.Geometry
