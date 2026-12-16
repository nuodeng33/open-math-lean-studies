import ParityModel
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! The isolated-equality part of §5 for arbitrary Borel events of the four
    physical Gaussian coordinates. There are no dynamical assumptions. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology
namespace MAIS.CoinLine.Parity
open Mixed

abbrev unpack := MeasurableEquiv.funUnique (Fin 1) Row
def energy (r : Row) := r.1 ^ 2 + (r.2.1 ^ 2 + (r.2.2.1 ^ 2 + r.2.2.2 ^ 2))
def exponent (σ : ℝ) := -1 / (2 * σ ^ 2)
def normalizer (σ : ℝ) := (√(2 * π * σ ^ 2))⁻¹ ^ 4

theorem normalizer_pos {σ : ℝ} (hs : 0 < σ) : 0 < normalizer σ := by
  unfold normalizer; positivity

private theorem row_density {σ : ℝ} (hs : 0 < σ) :
    rowLaw (variance σ) = (volume : Measure Row).withDensity
      (fun r => ENNReal.ofReal (normalizer σ * exp (exponent σ * energy r))) := by
  unfold rowLaw hiddenLaw γ
  have hm := measurable_gaussianPDF 0 (variance σ)
  have h2 : Measurable fun r : ℝ × ℝ =>
      gaussianPDF 0 (variance σ) r.1 * gaussianPDF 0 (variance σ) r.2 :=
    (hm.comp measurable_fst).mul (hm.comp measurable_snd)
  have h3 : Measurable fun r : Hidden =>
      gaussianPDF 0 (variance σ) r.1 *
        (gaussianPDF 0 (variance σ) r.2.1 * gaussianPDF 0 (variance σ) r.2.2) :=
    (hm.comp measurable_fst).mul (h2.comp measurable_snd)
  rw [gaussianReal_of_var_ne_zero _ (variance_ne hs),
    prod_withDensity hm hm, prod_withDensity hm h2, prod_withDensity hm h3]
  congr 1
  funext r
  unfold gaussianPDF
  simp only [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal_def, variance, NNReal.coe_mk, sub_zero,
    normalizer, energy, exponent, mul_add, Real.exp_add]
  simp only [div_eq_mul_inv, neg_mul, one_mul, mul_inv_rev]
  ring_nf

theorem integrable_energy {t : ℝ} (ht : t < 0) :
    Integrable (fun r : Row => exp (t * energy r)) := by
  have h := integrable_exp_neg_mul_sq (neg_pos.mpr ht)
  simp only [neg_neg] at h
  simpa only [energy, mul_add, Real.exp_add] using h.mul_prod (h.mul_prod (h.mul_prod h))

def raw (A : Set State) (σ : ℝ) :=
  mgf energy (volume.restrict (unpack.symm ⁻¹' A)) (exponent σ)

theorem gaussian_probability {σ : ℝ} (hσ : 0 < σ) (A : Set State) :
    (law σ).real A = normalizer σ * raw A σ := by
  have hu : MeasurePreserving unpack (law σ) (rowLaw (variance σ)) :=
    measurePreserving_funUnique (rowLaw (variance σ)) (Fin 1)
  change ((law σ) A).toReal = _
  rw [← hu.symm.measure_preimage_equiv A, row_density hσ, withDensity_apply']
  unfold raw mgf
  rw [← integral_const_mul]
  symm
  apply integral_eq_lintegral_of_nonneg_ae
  · exact Eventually.of_forall fun _ => mul_nonneg (normalizer_pos hσ).le (Real.exp_pos _).le
  · unfold energy
    fun_prop

theorem raw_analytic (A : Set State) : AnalyticOnNhd ℝ (raw A) (Ioi 0) := by
  intro σ hσ
  change 0 < σ at hσ
  have hE : AnalyticAt ℝ exponent σ :=
    analyticAt_const.div (analyticAt_const.mul (analyticAt_id.pow 2))
      (by change 2 * σ ^ 2 ≠ 0; positivity)
  apply AnalyticAt.comp _ hE
  apply analyticAt_mgf
  have he : exponent σ < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  refine mem_interior_iff_mem_nhds.mpr (mem_of_superset (Iio_mem_nhds he) ?_)
  intro t ht
  exact (integrable_energy ht).restrict

theorem scale_separation {A B : Set State}
    (h : ∃ σ : ℝ, 0 < σ ∧ (law σ).real A ≠ (law σ).real B) :
    ∀ σ : ℝ, 0 < σ → ∀ᶠ s in 𝓝[≠] σ, (law s).real A ≠ (law s).real B := by
  have he : ∀ᶠ s in codiscreteWithin (Ioi 0), raw A s ≠ raw B s := by
    refine ((raw_analytic A).eqOn_or_eventually_ne_of_preconnected
      (raw_analytic B) isPreconnected_Ioi).resolve_left ?_
    intro hEq
    obtain ⟨s,hs,hne⟩ := h
    exact hne (by rw [gaussian_probability hs, gaussian_probability hs, hEq hs])
  intro σ hσ
  have hn := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp he) σ hσ
  filter_upwards [hn, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hσ)] with s hs hpos
  change 0 < s at hpos
  rw [gaussian_probability hpos, gaussian_probability hpos]
  exact mt (mul_left_cancel₀ (normalizer_pos hpos).ne') (hs.resolve_right (fun hn => hn hpos))

end MAIS.CoinLine.Parity
