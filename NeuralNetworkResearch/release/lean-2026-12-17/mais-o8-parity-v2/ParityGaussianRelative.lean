import ParityGaussianRadial
/-! # Relative error of the transverse-density model and truncating the radius -/
noncomputable section
namespace MAIS.CoinLine.ParityGaussian
open MeasureTheory Set Real Filter
open scoped Topology ENNReal


def reweighted (b R : ℝ) (v : ℝ → ℝ) : ℝ :=
  ∫ r in Ioo (0:ℝ) R, v r * kernel 2 b r

def err (C R b : ℝ) : ℝ :=
   C * (Real.sqrt b)⁻¹ * (moment 3 1/moment 2 1) +
   (Real.sqrt 2)^3 * exp (-(b/2)*R^2)

theorem local_relative {b R C : ℝ} (hb : 0 < b) (hR : 0 < R) (hC : 0 ≤ C)
    {v : ℝ → ℝ} (hv : AEStronglyMeasurable v (volume.restrict (Ioo (0:ℝ) R)))
    (hd : ∀ᵐ r ∂volume.restrict (Ioo (0:ℝ) R), |v r-1| ≤ C*r) :
    |reweighted b R v-moment 2 b| ≤ err C R b*moment 2 b := by
  let f := fun r => kernel 2 b r
  let g := fun r => C*kernel 3 b r
  have hf : IntegrableOn f (Ioo (0:ℝ) R) := (integrable_radial hb 2).mono_set Ioo_subset_Ioi_self
  have hg : IntegrableOn g (Ioo (0:ℝ) R) :=
    ((integrable_radial hb 3).mono_set Ioo_subset_Ioi_self).const_mul C
  have hab : ∀ᵐ r ∂volume.restrict (Ioo (0:ℝ) R), |(v r-1)*f r| ≤ g r := by
    filter_upwards [hd,ae_restrict_mem measurableSet_Ioo] with r hr he
    rw [abs_mul,abs_of_nonneg (radial_nonneg b 2 he.1.le)]
    exact (mul_le_mul_of_nonneg_right hr (radial_nonneg b 2 he.1.le)).trans_eq (by
      unfold g kernel;ring)
  have hh : IntegrableOn (fun r => (v r-1)*f r) (Ioo (0:ℝ) R) :=
    hg.mono' ((hv.sub aestronglyMeasurable_const).mul hf.aestronglyMeasurable) (by simpa only [Real.norm_eq_abs] using hab)
  have he : reweighted b R v-head 2 b R = ∫ r in Ioo (0:ℝ) R, ((v r-1)*f r) := by
    unfold reweighted head
    change (∫ r in Ioo (0:ℝ) R, v r*f r)-(∫ r in Ioo (0:ℝ) R, f r) = _
    have hf' : IntegrableOn (fun r => v r*f r) (Ioo (0:ℝ) R) := by
      have hre : (fun r => v r*f r) = (fun r => (v r-1)*f r)+f := by ext r; simp only [Pi.add_apply]; ring
      rw [hre]
      exact hh.add hf
    rw [←integral_sub hf' hf]
    exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
  have ht : |reweighted b R v-head 2 b R| ≤ C*moment 3 b := by
    rw [he]
    calc
      _ ≤ ∫ r in Ioo (0:ℝ) R, |(v r-1)*f r| := abs_integral_le_integral_abs
      _ ≤ ∫ r in Ioo (0:ℝ) R, g r := integral_mono_ae hh.abs hg hab
      _ = C*head 3 b R := integral_const_mul C _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (setIntegral_mono_set (integrable_radial hb 3) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
          exact radial_nonneg b 3 hr.le)
          (Eventually.of_forall Ioo_subset_Ioi_self)) hC
  have ht0 : 0 ≤ tail 2 b R := by
    unfold tail
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact radial_nonneg b 2 (hR.trans hr).le
  have hsum := head_add_tail hb hR 2
  have h := (abs_sub_le (reweighted b R v) (head 2 b R) (moment 2 b)).trans
    (add_le_add ht (show |head 2 b R-moment 2 b| ≤ (Real.sqrt 2)^3*exp (-(b/2)*R^2)*moment 2 b by
      rw [show head 2 b R-moment 2 b = -tail 2 b R by linarith only [hsum],abs_neg,abs_of_nonneg ht0]
      exact tail_exp hb hR))
  rw [moment3_eq hb] at h
  unfold err
  linarith only [h]

theorem err_nonneg {C R b : ℝ} (hC : 0 ≤ C) (hb : 0 < b) : 0 ≤ err C R b := by
  unfold err
  have := moment_pos zero_lt_one 2
  have := moment_pos zero_lt_one 3
  positivity

theorem err_antitone {C R b a : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hab : a ≤ b) :
    err C R b ≤ err C R a := by
  have hM := div_nonneg (moment_pos zero_lt_one 3).le (moment_pos zero_lt_one 2).le
  unfold err
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (inv_anti₀ (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt hab)) hC) hM
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hab (sq_nonneg R)]

theorem err_tends {A R C : ℝ} (hA : 0 < A) (hR : 0 < R) :
    Tendsto (fun β : ℝ => err C R (β*A)) atTop (𝓝 0) := by
  have ht : Tendsto (fun β : ℝ => Real.sqrt (β*A)) atTop atTop := by
    simp only [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (show 0 < (1/2:ℝ) by norm_num)).comp
      ((tendsto_id.const_mul_atTop hA).congr (fun β => mul_comm A β))
  have h₁ := ht.inv_tendsto_atTop
  have h₂ : Tendsto (fun β : ℝ => exp (-(β*A/2)*R^2)) atTop (𝓝 0) := by
    have hm : Tendsto (fun β : ℝ => -((A/2)*R^2)*β) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (show -((A/2)*R^2) < 0 from neg_neg_of_pos (by positivity))
    exact (tendsto_exp_atBot.comp hm).congr (fun β => congrArg exp (by ring))
  unfold err
  simpa only [mul_zero,zero_mul,zero_add] using
    ((h₁.const_mul C).mul_const (moment 3 1/moment 2 1)).add (h₂.const_mul ((Real.sqrt 2)^3))

#print axioms local_relative
#print axioms err_tends


end MAIS.CoinLine.ParityGaussian
