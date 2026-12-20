module
public import FrameLaw
@[expose] public section

/-! Probability of any planar angular patch viewed from a positive cube
face. A variance identity replaces explicit polar-coordinate machinery. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

variable {v : ℝ≥0} {n : ℝ} {S : Set Point}

theorem gaussian_half_sq (hv : v ≠ 0) :
    (∫ t : ℝ in Ioi 0, gaussianPDFReal 0 v t * t^2) = v / 2 := by
  have hsq : (∫ t : ℝ, t^2 ∂γ v) = (v : ℝ) := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa only [integral_id_gaussianReal, sub_zero] using h
  rw [γ,gaussianReal_of_var_ne_zero _ hv,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _)
      (ae_of_all _ (fun _ => lt_top_iff_ne_top.mpr gaussianPDF_ne_top))] at hsq
  simp only [toReal_gaussianPDF,smul_eq_mul] at hsq
  have e := integral_comp_abs (f := fun t => gaussianPDFReal 0 v t * t^2)
  have he (t : ℝ) : gaussianPDFReal 0 v |t| = gaussianPDFReal 0 v t := by
    simp [gaussianPDFReal]
  simp only [he,sq_abs,hsq] at e
  linarith only [e]

def a2 (n : ℝ) (b : Point) := n^2+b.1^2+b.2^2
def angular (n : ℝ) (b : Point) := n / (4*π * (√(a2 n b))^3)

theorem a2_pos (hn : 0 < n) (b : Point) : 0 < a2 n b := by
  unfold a2
  positivity

theorem norm_patch (hn : 0 < n) (b : Point) (y : ℝ) :
    norm₂ (y, (|y|/n) • b)^2 = (√(a2 n b) / n * y)^2 := by
  simp only [norm2_sq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_pow,div_pow,sq_abs,
    Real.sq_sqrt (a2_pos hn b).le]
  unfold a2
  field_simp

theorem row_slice (hv : v ≠ 0) (hn : 0 < n) (b : Point) (y : ℝ) :
    (|y|/n)^2 * p3 v (y, (|y|/n) • b) =
      (1/(2*π*v*a2 n b)) * (gaussianPDFReal 0 v (√(a2 n b)/n*y) * (√(a2 n b)/n*y)^2) := by
  have hv' : 0 < (v:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have ha := a2_pos hn b
  rw [p3_radial,norm_patch hn,gaussianPDFReal,sub_zero]
  have hb : 0 < (2*π*v:ℝ) := by positivity
  rw [div_pow,sq_abs,mul_pow,div_pow,Real.sq_sqrt ha.le]
  field_simp
  rw [Real.sq_sqrt hb.le]
  ring

def patch (n : ℝ) (S : Set Point) :=
  {u : Hidden | 0 < u.1 ∧ (n/u.1) • u.2 ∈ S}

theorem patch_m (hs : MeasurableSet S) : MeasurableSet (patch n S) :=
  (measurableSet_lt measurable_const measurable_fst).inter (hs.preimage (by fun_prop))

theorem patch_cone (n : ℝ) (S : Set Point) : cone (patch n S) := by
  intro c hc u
  simp only [patch,mem_setOf_eq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_smul]
  rw [show n/(c*u.1) * c = n/u.1 by
    by_cases hu : u.1 = 0
    · simp [hu]
    field_simp]
  simp [hc]

theorem patch_inner (hv : v ≠ 0) (hn : 0 < n) (S : Set Point) (b : Point) :
    (∫ y : ℝ, (|y|/n)^2 * (patch n S).indicator (p3 v) (y,(|y|/n) • b)) =
      S.indicator (angular n) b := by
  have he (y : ℝ) :
      (y,(|y|/n) • b) ∈ patch n S ↔ 0 < y ∧ b ∈ S := by
    change (0 < y ∧ (n/y) • (|y|/n) • b ∈ S) ↔ _
    by_cases hy : 0 < y
    · rw [smul_smul,abs_of_pos hy,show n/y*(y/n)=1 by field_simp,one_smul]
    · simp [hy]
  by_cases hs : b ∈ S
  · have h (y : ℝ) :
        (|y|/n)^2 * (patch n S).indicator (p3 v) (y,(|y|/n) • b) =
          (Ioi 0).indicator (fun t => (|t|/n)^2 * p3 v (t,(|t|/n) • b)) y := by
      simp only [indicator,he,mem_Ioi,hs]
      split <;> simp_all
    simp_rw [h]
    have ha := a2_pos hn b
    have hv' : 0 < (v:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
    rw [integral_indicator measurableSet_Ioi,indicator_of_mem hs]
    simp_rw [row_slice hv hn]
    rw [integral_const_mul,integral_comp_mul_left_Ioi
      (fun t => gaussianPDFReal 0 v t * t^2) 0 (div_pos (sqrt_pos.mpr ha) hn),
      mul_zero,gaussian_half_sq hv,smul_eq_mul,angular]
    field_simp
    rw [Real.sq_sqrt ha.le]
    ring
  · rw [indicator_of_notMem hs]
    apply integral_eq_zero_of_ae
    apply ae_of_all
    intro y
    simp [show (y,(|y|/n) • b) ∉ patch n S by simp [he,hs]]

theorem patch_mass (hv : v ≠ 0) (hn : 0 < n) (hs : MeasurableSet S) :
    (hiddenLaw v).real (patch n S) = ∫ b in S, angular n b := by
  have hm : MeasurableSet (patch n S) := patch_m hs
  have hi : Integrable (fun q : Point × ℝ => (patch n S).indicator (p3 v) q.swap)
      ((volume : Measure Point).prod volume) :=
    ((p3_integrable v).indicator hm).swap
  have hr : ∀ᵐ y : ℝ, 0 < |y|/n := by
    have hz : ∀ᵐ y : ℝ, y ≠ 0 := by rw [ae_iff];simp
    filter_upwards [hz] with y hy
    exact div_pos (abs_pos.mpr hy) hn
  rw [mass3 hv hm]
  change (∫ q, (patch n S).indicator (p3 v) q ∂(volume : Measure ℝ).prod volume) = _
  letI : Measure.IsAddHaarMeasure (volume : Measure Point) := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  rw [←integral_prod_swap,rescale hi (((p3_m v).indicator hm).comp measurable_swap)
    (by fun_prop) hr]
  simp only [Prod.swap_prod_mk,Module.finrank_prod,Module.finrank_self,
    show (1:ℕ)+1=2 by decide, patch_inner hv hn S]
  exact integral_indicator hs

#print axioms patch_mass
end MAIS.CoinLine.Mixed.Geometry
