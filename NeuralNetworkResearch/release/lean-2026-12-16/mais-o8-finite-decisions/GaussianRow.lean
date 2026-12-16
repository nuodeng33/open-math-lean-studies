import FreezeEvents
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod

/-! A one-dimensional proof of the Gaussian bound, avoiding the ratio density.
v is the variance σ². Conditional on all hidden coordinates, the readout is
still an independent real Gaussian. The bound uses only its density maximum
and E|uᵢ|≤√v for each hidden coordinate. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
namespace MAIS.CoinLine.Mixed

abbrev γ (v : ℝ≥0) := gaussianReal 0 v
abbrev hiddenLaw (v : ℝ≥0) := (γ v).prod ((γ v).prod (γ v))
abbrev rowLaw (v : ℝ≥0) := (γ v).prod (hiddenLaw v)

variable {v : ℝ≥0} {D : ℝ}

theorem abs_integrable (v : ℝ≥0) : Integrable (fun t => |t|) (γ v) :=
  ((memLp_id_gaussianReal' 1 (by norm_num) (μ := 0) (v := v)).integrable le_rfl).abs

theorem abs_moment (hv : 0 < v) : (∫ t, |t| ∂γ v) ≤ √(v : ℝ) := by
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  have hs := Real.sqrt_pos.mpr hv'
  have hsq : (∫ t : ℝ, t^2 ∂γ v) = (v : ℝ) := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa only [integral_id_gaussianReal, sub_zero] using h
  have ht : Integrable (fun t : ℝ => t^2) (γ v) :=
    (memLp_id_gaussianReal' 2 (by norm_num) (μ := 0) (v := v)).integrable_sq
  have h := integral_mono ((abs_integrable v).const_mul (2 * √(v : ℝ)))
    (ht.add (integrable_const (v : ℝ))) (by
      intro t
      change 2 * √(v : ℝ) * |t| ≤ t ^ 2 + (v : ℝ)
      nlinarith only [sq_nonneg (|t| - √(v : ℝ)), sq_abs t,
        Real.sq_sqrt hv'.le])
  change (∫ t, 2 * √(v : ℝ) * |t| ∂γ v) ≤ (∫ t, t^2 + (v : ℝ) ∂γ v) at h
  rw [integral_const_mul, integral_add ht (integrable_const _), hsq, integral_const,
    measureReal_univ_eq_one, one_smul] at h
  exact le_of_mul_le_mul_left (a := √(v : ℝ))
    (by nlinarith only [h, Real.sq_sqrt hv'.le]) hs

theorem hidden_integrable (v : ℝ≥0) : Integrable norm₁ (hiddenLaw v) :=
  (((abs_integrable v).comp_fst ((γ v).prod (γ v))).add
    (((abs_integrable v).comp_fst (γ v)).comp_snd (γ v))).add
    (((abs_integrable v).comp_snd (γ v)).comp_snd (γ v))

theorem hidden_moment (hv : 0 < v) :
    (∫ u, norm₁ u ∂hiddenLaw v) ≤ 3 * √(v : ℝ) := by
  have hi := abs_integrable v
  have ha := hi.comp_fst ((γ v).prod (γ v))
  have hb := (hi.comp_fst (γ v)).comp_snd (γ v)
  have hc := (hi.comp_snd (γ v)).comp_snd (γ v)
  have hab : Integrable (fun u : Hidden => |u.1| + |u.2.1|) (hiddenLaw v) := ha.add hb
  unfold norm₁ hiddenLaw
  rw [integral_add hab hc, integral_add ha hb,
    integral_fun_fst (fun t : ℝ => |t|),
    integral_fun_snd (fun x : ℝ × ℝ => |x.1|),
    integral_fun_snd (fun x : ℝ × ℝ => |x.2|),
    integral_fun_fst (fun t : ℝ => |t|), integral_fun_snd (fun t : ℝ => |t|)]
  simp only [measureReal_univ_eq_one, one_smul]
  linarith only [abs_moment hv]

theorem interval_cap (hv : 0 < v) (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    γ v (Set.Icc t (t+r)) ≤ ENNReal.ofReal (r / √(2 * π * v)) := by
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  rw [gaussianReal_apply_eq_integral _ hv.ne']
  apply ENNReal.ofReal_le_ofReal
  let A := (√(2 * π * v))⁻¹
  have hA : 0 ≤ A := by unfold A; positivity
  have hpdf (u : ℝ) : gaussianPDFReal 0 v u ≤ A := by
    unfold gaussianPDFReal
    exact mul_le_of_le_one_right hA
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  have hc : IntegrableOn (fun _ : ℝ => A) (Set.Icc t (t+r)) :=
    integrableOn_const (by simp)
  refine (integral_mono (integrable_gaussianPDFReal 0 v).restrict hc hpdf).trans ?_
  rw [setIntegral_const, Real.volume_real_Icc_of_le (le_add_of_nonneg_right hr)]
  simp [A, div_eq_mul_inv]

theorem row_band_integral (L : ℕ) (hv : 0 < v) (hD : 0 < D) :
    rowLaw v (band L D) ≤ ENNReal.ofReal
      ((∫ u, norm₁ u ∂hiddenLaw v) / D / √(2 * π * v)) := by
  have hI : Integrable (fun u => norm₁ u / D / √(2 * π * v)) (hiddenLaw v) :=
    ((hidden_integrable v).div_const D).div_const _
  rw [Measure.prod_apply_symm (band_m L D), ← integral_div, ← integral_div,
    ofReal_integral_eq_lintegral_ofReal hI]
  · apply lintegral_mono
    intro u
    obtain ⟨t,ht⟩ := single_interval L D u
    exact (measure_mono ht).trans (interval_cap hv t (div_nonneg (norm₁_nn u) hD.le))
  · exact ae_of_all _ fun u =>
      div_nonneg (div_nonneg (norm₁_nn u) hD.le) (Real.sqrt_nonneg _)

theorem row_bound (L : ℕ) (hv : 0 < v) (hD : 0 < D) :
    (rowLaw v).real (band L D) ≤ 3 / (√(2 * π) * D) := by
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  have hs := Real.sqrt_pos.mpr hv'
  have h : rowLaw v (band L D) ≤ ENNReal.ofReal (3 / (√(2 * π) * D)) := by
    refine (row_band_integral L hv hD).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (hidden_moment hv) hD.le) (Real.sqrt_nonneg _)).trans ?_
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * π)]
    apply le_of_eq
    field_simp
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

#print axioms row_bound
end MAIS.CoinLine.Mixed
