import ParityScalar
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! §5: estimates of omitted trajectories need only essential inequalities
    on the actual sets. There is no regularity or uniform-density assumption
    at the bottom of the terminal support. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology
namespace MAIS.CoinLine.Parity
open Mixed

/-- Uniform in the event A and all β ≥ 1. -/
theorem radial_tail {A : Set State} {c β : ℝ} (hb : 1 ≤ β)
    (hc : ∀ᵐ r ∂volume.restrict (unpack.symm ⁻¹' A), c ≤ energy r) :
    mass A β ≤ (exp c * (∫ r : Row, exp (-1 * energy r))) * exp (-β * c) := by
  have h1 := integrable_energy (show (-1 : ℝ) < 0 by norm_num)
  have hβ := integrable_energy (show -β < 0 by linarith)
  let d := exp c * exp (-β*c)
  have hd : 0 ≤ d := by unfold d; positivity
  calc
    mass A β ≤ ∫ r in unpack.symm ⁻¹' A, d * exp (-1 * energy r) := by
      apply integral_mono_ae hβ.restrict ((h1.const_mul d).restrict)
      filter_upwards [hc] with r hr
      dsimp [d]
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hr)]
    _ ≤ d * (∫ r : Row, exp (-1 * energy r)) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral h1 (Eventually.of_forall (fun _ => (Real.exp_pos _).le))) hd
    _ = _ := by unfold d; ring

/-- Exponential losses are negligible compared with any positive patch of
    lower essential terminal norm, including the β^(-3/2) Jacobian scaling. -/
theorem tail_vs_patch {b c K : ℝ} (hbc : b < c) (hk : 0 < K) (C : ℝ) :
    ∀ᶠ β : ℝ in atTop, C * exp (-β * c) <
      K * (β ^ (3 / 2 : ℝ))⁻¹ * exp (-β * b) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3/2) (c-b) (sub_pos.mpr hbc)
  have t : Tendsto (fun β : ℝ => C*(β^(3/2 : ℝ) * exp (-(c-b) * β))) atTop (𝓝 0) := by
    simpa only [mul_zero] using h.const_mul C
  filter_upwards [t.eventually (gt_mem_nhds hk), eventually_gt_atTop (0 : ℝ)] with β ht hb
  have hp : 0 < β ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hb _
  have e : -β*c = -(c-b)*β + -β*b := by ring
  rw [e, Real.exp_add, ← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (Real.exp_pos _)
  rw [← div_eq_mul_inv, lt_div_iff₀ hp]
  simpa only [mul_comm, mul_left_comm, mul_assoc] using ht

/-- Exact positivity consequence of (11) with a strictly positive margin,
    a vanishing relative error and a separated tail. The two physical
    inequalities, rather than their conclusion, are explicit hypotheses. -/
theorem gap_from_comparison {η a d b c K C : ℝ} {J err : ℝ → ℝ}
    (hmargin : d < a) (hbc : b < c) (hk : 0 < K) (herr : Tendsto err atTop (𝓝 0))
    (hpatch : ∀ᶠ β : ℝ in atTop, K * (β ^ (3 / 2 : ℝ))⁻¹ * exp (-β * b) ≤ J β)
    (hp : ∀ᶠ β : ℝ in atTop, (a - err β) * J β ≤ mass (plus η) β)
    (hm : ∀ᶠ β : ℝ in atTop, mass (minus η) β ≤ (d + err β) * J β + C * exp (-β * c)) :
    ∀ᶠ β : ℝ in atTop, mass (minus η) β < mass (plus η) β := by
  let δ := (a-d)/2
  have hδ : 0 < δ := by unfold δ; linarith
  have hε := herr.eventually (gt_mem_nhds (show 0 < δ/2 by positivity))
  have ht := tail_vs_patch hbc (mul_pos hδ hk) C
  filter_upwards [hε,ht,hpatch,hp,hm,eventually_gt_atTop (0 : ℝ)]
    with β he ht' hj hp' hm' hb
  have hJ : 0 < J β := lt_of_lt_of_le (by positivity) hj
  have hd : d + err β + δ ≤ a - err β := by unfold δ at *; linarith
  have ht'' : C * exp (-β * c) < δ * J β := by
    apply ht'.trans_le
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hj hδ.le
  calc
    _ ≤ _ := hm'
    _ < (d + err β) * J β + δ * J β := add_lt_add_left ht'' _
    _ = (d + err β + δ) * J β := (add_mul _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right hd hJ.le).trans hp'

end MAIS.CoinLine.Parity
