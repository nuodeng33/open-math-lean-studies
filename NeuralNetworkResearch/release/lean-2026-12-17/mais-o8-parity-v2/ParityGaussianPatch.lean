import ParityGaussianComparison
/-! # A positive terminal patch produces the polynomial-exponential lower scale -/
noncomputable section
namespace MAIS.CoinLine.ParityGaussian
open MeasureTheory Set Real Filter
open scoped Topology ENNReal


variable {μ : Measure ℝ} [IsFiniteMeasure μ] {A t : ℝ → ℝ} {Cstar m M b : ℝ}
def patch (t : ℝ → ℝ) (b : ℝ) := {s : ℝ | t s ≤ b}

theorem patch_integral (ht : Measurable t) (hA : Measurable A)
    (ht' : ∀ᵐ s ∂μ, 0 ≤ t s) (hm : 0 < m) (hM : 0 < M)
    (hA' : ∀ᵐ s ∂μ, m ≤ A s ∧ A s ≤ M)
    (hstar : 0 < Cstar) (hp : 0 < μ (patch t b)) :
    ∃ V : ℝ, 0 < V ∧ ∀ β : ℝ, 0 < β →
      V*(β^(3/2:ℝ))⁻¹*exp (-β*b) ≤ J μ t A β Cstar := by
  have hme : MeasurableSet (patch t b) := measurableSet_le ht measurable_const
  have hp1 : 0 < μ.real (patch t b) := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  let V := Cstar*μ.real (patch t b)*moment 2 M
  have hV : 0 < V := by unfold V;have := moment_pos hM 2; positivity
  refine ⟨V,hV,fun β hβ => ?_⟩
  let B := patch t b
  let f := fun s => exp (-β*t s)*moment 2 (β*A s)
  have hf : Integrable f μ := integrable_reference hβ hm hA ht (hA'.mono fun _ => And.left) ht'
  have hfe : 0 ≤ᵐ[μ] f := by
    filter_upwards [hA'] with s h
    have := moment_pos (mul_pos hβ (hm.trans_le h.1)) 2
    unfold f
    positivity
  have hg : exp (-β*b)*moment 2 (β*M)*μ.real B ≤ ∫ s in B, f s ∂μ := by
    have h : (∫ _ in B, exp (-β*b)*moment 2 (β*M) ∂μ) ≤ ∫ s in B, f s ∂μ := by
      apply integral_mono_ae (integrable_const _) hf.restrict
      filter_upwards [ae_restrict_mem (show MeasurableSet B from hme),
        ae_restrict_of_ae hA'] with s hs ha
      have he : exp (-β*b) ≤ exp (-β*t s) := exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (show t s ≤ b from hs) (neg_nonpos.mpr hβ.le))
      have hμ := moment_antitone (mul_pos hβ (hm.trans_le ha.1))
        (mul_le_mul_of_nonneg_left ha.2 hβ.le) 2
      exact mul_le_mul he hμ (moment_pos (mul_pos hβ hM) 2).le (exp_pos _).le
    simpa only [setIntegral_const,smul_eq_mul,mul_comm (μ.real B)] using h
  have hu := hg.trans (setIntegral_le_integral hf hfe)
  have hr : (Real.sqrt β)⁻¹^3 = (β^(3/2:ℝ))⁻¹ := by
    rw [inv_pow,sqr_cubed hβ.le]
  have hm' := radial_scale_const hM hβ 2
  rw [hm',hr] at hu
  unfold J V
  linarith only [mul_le_mul_of_nonneg_left hu hstar.le]

#print axioms patch_integral


end MAIS.CoinLine.ParityGaussian
