import ParityChartPlus11
/-! # Nonnegative weighted Gaussian radial sections; no joint density selection. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter
open scoped Topology ENNReal
open MAIS.CoinLine.ParityGaussian MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

def weightedBand (β Cstar : ℝ) (t A w : ℝ→ℝ) (z : ℝ × ℝ) : ℝ :=
  Cstar*z.1^2*w z.2*exp (-β*(t z.2 + A z.2*z.1^2))

theorem weighted_sections_lintegral {μ : Measure ℝ} [IsFiniteMeasure μ]
    {β Cstar R C m H : ℝ} {t A w : ℝ→ℝ} {K : ℝ→ℝ→ℝ}
    (hβ : 0 < β) (hCstar : 0 ≤ Cstar) (hR : 0 < R) (hC : 0 ≤ C) (hm : 0 < m)
    (ht : Measurable t) (hA : Measurable A) (hwm : Measurable w)
    (ht' : ∀ᵐ s ∂μ, 0 ≤ t s) (hA' : ∀ᵐ s ∂μ, m ≤ A s) (hw : ∀ᵐ s ∂μ, 0 ≤ w s ∧ w s ≤ H)
    (hk : Measurable (fun z : ℝ × ℝ => K z.1 z.2)) (ha : AreaBound μ R C K)
    (h0 : ∀ r ∈ Ioo 0 R, ∀ᵐ s ∂μ, 0 ≤ K s r) :
    ENNReal.ofReal (sectionIntegral μ t A w K β R Cstar) =
      ∫⁻ r in Ioo 0 R, ∫⁻ s, ENNReal.ofReal (weightedBand β Cstar t A w (r,s))
        ∂μ.withDensity (fun s => ENNReal.ofReal (K s r)) := by
  have hwMeas : Measurable (weightedBand β Cstar t A w) := by unfold weightedBand;fun_prop
  let N := volume.restrict (Ioo (0:ℝ) R)
  let f (z : ℝ × ℝ) := K z.2 z.1 * weightedBand β Cstar t A w z
  have hN : IsFiniteMeasure N := by
    refine ⟨?_⟩
    simp [N, Real.volume_Ioo]
  have hf : Measurable f := (hk.comp measurable_swap).mul hwMeas
  have hsect : ∀ᵐ r ∂N, ∀ᵐ s ∂μ, 0 ≤ K s r ∧ |K s r| ≤ 1+C*R := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    filter_upwards [h0 r hr,ha r hr] with s hs hs'
    have htri := abs_sub_abs_le_abs_sub (K s r) 1
    exact ⟨hs, by linarith only [htri,hs',mul_le_mul_of_nonneg_left hr.2.le hC,abs_one (α:=ℝ)]⟩
  have hbound : ∀ᵐ r ∂N, ∀ᵐ s ∂μ,
      0 ≤ f (r,s) ∧ ‖f (r,s)‖ ≤ (1+C*R)*(Cstar*R^2*H) := by
    filter_upwards [hsect,ae_restrict_mem measurableSet_Ioo] with r hr hRr
    filter_upwards [hr,ht',hA',hw] with s hs hts hAs hws
    have hAs0 : 0 ≤ A s := hm.le.trans hAs
    have hexp : exp (-β*(t s+A s*r^2)) ≤ 1 := by
      apply exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le)
        (add_nonneg hts (mul_nonneg hAs0 (sq_nonneg _)))
    have hpw : 0 ≤ weightedBand β Cstar t A w (r,s) :=
      mul_nonneg (mul_nonneg (mul_nonneg hCstar (sq_nonneg r)) hws.1) (exp_pos _).le
    have hw' : weightedBand β Cstar t A w (r,s) ≤ Cstar*R^2*H := by
      unfold weightedBand
      exact (mul_le_of_le_one_right (mul_nonneg (mul_nonneg hCstar (sq_nonneg _)) hws.1) hexp).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRr.1.le hRr.2.le _) hCstar)
          hws.2 hws.1 (mul_nonneg hCstar (sq_nonneg _)))
    have hn : 0 ≤ f (r,s) := mul_nonneg hs.1 hpw
    refine ⟨hn,?_⟩
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact mul_le_mul ((le_abs_self _).trans hs.2) hw' hpw
      (by positivity)
  have hnn : ∀ᵐ z ∂N.prod μ, 0 ≤ f z :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hf)).mpr
      (hbound.mono fun _ h => h.mono fun _ => And.left)
  have hfi : Integrable f (N.prod μ) := by
    refine (integrable_const ((1+C*R)*(Cstar*R^2*H))).mono' hf.aestronglyMeasurable ?_
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_le hf.norm measurable_const)).mpr
      (hbound.mono fun _ h => h.mono fun _ => And.right)
  have hboch : sectionIntegral μ t A w K β R Cstar = ∫ z, f z ∂N.prod μ := by
    have hw' : ∀ᵐ s ∂μ, |w s| ≤ H := hw.mono fun _ h => by rw [abs_of_nonneg h.1]; exact h.2
    rw [section_swap hβ hm hR hC ht hA hwm hk ht' hA' hw' ha,
      integral_prod _ hfi,←integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    change Cstar * (∫ s, exp (-β*t s)*w s*K s r*kernel 2 (β*A s) r ∂μ) = ∫ s, f (r,s) ∂μ
    rw [←integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [kernel,f,weightedBand]
    rw [show -β*(t s+A s*r^2) = -β*t s+ -(β*A s)*r^2 by ring,exp_add]
    ring
  have hfm : Measurable (fun z => ENNReal.ofReal (f z)) := ENNReal.measurable_ofReal.comp hf
  rw [hboch,ofReal_integral_eq_lintegral_ofReal hfi hnn,lintegral_prod _ hfm.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hKr : Measurable (fun s => ENNReal.ofReal (K s r)) :=
    ENNReal.measurable_ofReal.comp (hk.comp (measurable_id.prodMk measurable_const))
  have hWr : Measurable (fun s => ENNReal.ofReal (weightedBand β Cstar t A w (r,s))) :=
    ENNReal.measurable_ofReal.comp (hwMeas.comp (measurable_const.prodMk measurable_id))
  rw [lintegral_withDensity_eq_lintegral_mul _ hKr hWr]
  refine lintegral_congr_ae ?_
  filter_upwards [h0 r hr] with s hs
  change ENNReal.ofReal (K s r * weightedBand β Cstar t A w (r,s)) = ENNReal.ofReal (K s r) * ENNReal.ofReal (weightedBand β Cstar t A w (r,s))
  exact ENNReal.ofReal_mul hs


#print axioms weighted_sections_lintegral


end MAIS.CoinLine.ParityChart
