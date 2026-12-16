import ParityChartFiber
import ParityGaussianFubini
/-! # Convert exact conditional densities to the hypothesis of §5 (11). -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter
open scoped Topology ENNReal
open MAIS.CoinLine.ParityGaussian MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

def positiveWeight (β η d : ℝ) (z : ℝ × ℝ) : ℝ :=
  chartConstant η * z.1^2 * exp (-β * (tRay η z.2 + Apos d qRay z.2*z.1^2))

theorem positiveWeight_m (β η d : ℝ) : Measurable (positiveWeight β η d) := by
  unfold positiveWeight tRay Apos bandPos qRay ParityGaussian.D
  fun_prop

theorem chartConstant_pos {η : ℝ} (hη : 0 < η) : 0 < chartConstant η := by
  have h := side_pos hη
  have h' := axis_norm_pos
  unfold chartConstant
  positivity

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {K : ℝ→ℝ→ℝ} {β η d R C : ℝ}

theorem sections_lintegral (hβ : 0 < β) (hη : 0 < η) (hd : 0 < d) (hR : 0 < R) (hC : 0 ≤ C)
    (hI : ∀ᵐ s ∂μ, 0 < qRay s ∧ qRay s < 1)
    (hk : Measurable (fun z : ℝ × ℝ => K z.1 z.2)) (ha : AreaBound μ R C K)
    (h0 : ∀ r ∈ Ioo 0 R, ∀ᵐ s ∂μ, 0 ≤ K s r) :
    ENNReal.ofReal (sectionIntegral μ (tRay η) (Apos d qRay) (fun _ => 1) K β R (chartConstant η)) =
      ∫⁻ r in Ioo 0 R, ∫⁻ s, ENNReal.ofReal (positiveWeight β η d (r,s))
        ∂μ.withDensity (fun s => ENNReal.ofReal (K s r)) := by
  let N := volume.restrict (Ioo (0:ℝ) R)
  let f (z : ℝ × ℝ) := K z.2 z.1 * positiveWeight β η d z
  have hN : IsFiniteMeasure N := by
    refine ⟨?_⟩
    simp [N, Real.volume_Ioo]
  have hf : Measurable f := (hk.comp measurable_swap).mul (positiveWeight_m β η d)
  have hsect : ∀ᵐ r ∂N, ∀ᵐ s ∂μ, 0 ≤ K s r ∧ |K s r| ≤ 1+C*R := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    filter_upwards [h0 r hr,ha r hr] with s hs hs'
    have htri := abs_sub_abs_le_abs_sub (K s r) 1
    exact ⟨hs, by linarith only [htri,hs',mul_le_mul_of_nonneg_left hr.2.le hC,abs_one (α:=ℝ)]⟩
  have hbound : ∀ᵐ r ∂N, ∀ᵐ s ∂μ,
      0 ≤ f (r,s) ∧ ‖f (r,s)‖ ≤ (1+C*R)*(chartConstant η*R^2) := by
    filter_upwards [hsect,ae_restrict_mem measurableSet_Ioo] with r hr hRr
    filter_upwards [hr,hI] with s hs hIs
    have hc := (chartConstant_pos hη).le
    have ht : 0 ≤ tRay η s := by unfold tRay; exact div_nonneg (mul_nonneg (sq_nonneg _) constants.2.1.le) hη.le
    have hA := (show (0:ℝ) ≤ 3 by norm_num).trans (pos_min hd hIs.1.le hIs.2)
    have hexp : exp (-β*(tRay η s+Apos d qRay s*r^2)) ≤ 1 := by
      apply exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le)
        (add_nonneg ht (mul_nonneg hA (sq_nonneg _)))
    have hw : 0 ≤ positiveWeight β η d (r,s) := by unfold positiveWeight;positivity
    have hw' : positiveWeight β η d (r,s) ≤ chartConstant η*R^2 := by
      unfold positiveWeight
      exact (mul_le_of_le_one_right (mul_nonneg hc (sq_nonneg _)) hexp).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRr.1.le hRr.2.le _) hc)
    have hn : 0 ≤ f (r,s) := mul_nonneg hs.1 hw
    refine ⟨hn,?_⟩
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact mul_le_mul ((le_abs_self _).trans hs.2) hw' hw
      (by positivity)
  have hnn : ∀ᵐ z ∂N.prod μ, 0 ≤ f z :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hf)).mpr
      (hbound.mono fun _ h => h.mono fun _ => And.left)
  have hfi : Integrable f (N.prod μ) := by
    refine (integrable_const ((1+C*R)*(chartConstant η*R^2))).mono' hf.aestronglyMeasurable ?_
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_le hf.norm measurable_const)).mpr
      (hbound.mono fun _ h => h.mono fun _ => And.right)
  have hboch : sectionIntegral μ (tRay η) (Apos d qRay) (fun _ => 1) K β R (chartConstant η) =
      ∫ z, f z ∂N.prod μ := by
    have ht : Measurable (tRay η) := by unfold tRay;fun_prop
    have hA : Measurable (Apos d qRay) := by unfold Apos bandPos qRay ParityGaussian.D;fun_prop
    rw [section_swap hβ (by norm_num : 0<(3:ℝ)) hR hC ht hA measurable_const hk
      (Eventually.of_forall fun s => by unfold tRay; exact div_nonneg (mul_nonneg (sq_nonneg _) constants.2.1.le) hη.le)
      (hI.mono fun _ h => pos_min hd h.1.le h.2)
      (Eventually.of_forall fun _ => abs_one.le) ha,integral_prod _ hfi,←integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    change chartConstant η * (∫ s, exp (-β*tRay η s)*1*K s r*kernel 2 (β*Apos d qRay s) r ∂μ) = ∫ s, f (r,s) ∂μ
    rw [←integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [kernel, f, positiveWeight, Prod.fst, Prod.snd]
    rw [show -β*(tRay η s + Apos d qRay s*r^2) = -β*tRay η s + -(β*Apos d qRay s)*r^2 by ring,exp_add]
    ring
  have hfm : Measurable (fun z => ENNReal.ofReal (f z)) := ENNReal.measurable_ofReal.comp hf
  rw [hboch,ofReal_integral_eq_lintegral_ofReal hfi hnn,lintegral_prod _ hfm.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hKr : Measurable (fun s => ENNReal.ofReal (K s r)) :=
    ENNReal.measurable_ofReal.comp (hk.comp (measurable_id.prodMk measurable_const))
  have hWr : Measurable (fun s => ENNReal.ofReal (positiveWeight β η d (r,s))) :=
    ENNReal.measurable_ofReal.comp ((positiveWeight_m β η d).comp (measurable_const.prodMk measurable_id))
  rw [lintegral_withDensity_eq_lintegral_mul _ hKr hWr]
  refine lintegral_congr_ae ?_
  filter_upwards [h0 r hr] with s hs
  change ENNReal.ofReal (K s r * positiveWeight β η d (r,s)) = ENNReal.ofReal (K s r) * ENNReal.ofReal (positiveWeight β η d (r,s))
  exact ENNReal.ofReal_mul hs

#print axioms sections_lintegral


end MAIS.CoinLine.ParityChart
