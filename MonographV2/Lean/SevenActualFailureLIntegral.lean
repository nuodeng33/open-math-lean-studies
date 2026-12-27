import SevenTTotalActual
open MeasureTheory Set
open scoped ENNReal BigOperators Interval
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2500000
attribute [local irreducible] actualParamMixture actualKTotal

/-- The k-cell real failure is exactly its nonnegative Lebesgue integral;
this is needed to use the actual physical Jacobian in the volume bound. -/
theorem actualKCell_lintegral (n k:ℕ) (σ sγ sΔ t:ℝ) :
    (∫⁻ κ in Ioc (sevenKGrid k) (sevenKGrid (k+1)),
      ENNReal.ofReal (812-actualParamMixture n k σ sγ sΔ t κ)) =
    ENNReal.ofReal (∫ κ in sevenKGrid k..sevenKGrid (k+1),
      812-actualParamMixture n k σ sγ sΔ t κ) := by
  have hlu:sevenKGrid k≤sevenKGrid (k+1):=by unfold sevenKGrid;push_cast;linarith
  have hI := (intervalIntegrable_const (c:=(812:ℝ))).sub
    (actualParamMixture_integrable n k σ sγ sΔ t _ _ hlu)
  rw [intervalIntegral.integral_of_le hlu]
  symm
  apply ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlu).mp hI)
  filter_upwards with κ
  have h:= (actualQMixture_range n k σ (sγ*t^2) (sΔ*t*κ)).2
  unfold actualParamMixture
  exact sub_nonneg.mpr h

theorem actualKTotal_lintegral (n:ℕ) (σ sγ sΔ t:ℝ) :
    (∑ k∈Finset.range 288, ∫⁻ κ in Ioc (sevenKGrid k) (sevenKGrid (k+1)),
      ENNReal.ofReal (812-actualParamMixture n k σ sγ sΔ t κ)) =
    ENNReal.ofReal (actualKTotal n σ sγ sΔ t) := by
  simp_rw [actualKCell_lintegral]
  unfold actualKTotal
  symm
  apply ENNReal.ofReal_sum_of_nonneg
  intro k _
  apply intervalIntegral.integral_nonneg (by unfold sevenKGrid;push_cast;linarith)
  intro κ _
  unfold actualParamMixture
  exact sub_nonneg.mpr (actualQMixture_range n k σ (sγ*t^2) (sΔ*t*κ)).2

private theorem actualTIntegrable (n:ℕ) (hn:n<24) (σ sγ sΔ:ℝ) :
    IntervalIntegrable (fun t=>t^2*actualKTotal (n+1) σ sγ sΔ t) volume
      (sevenTGrid n) (sevenTGrid (n+1)) := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (sevenTGrid_mono n)]
  have hf : Measurable (fun t=>t^2*actualKTotal (n+1) σ sγ sΔ t) :=
    (measurable_id.pow_const _).mul (actualKTotal_measurable (n+1) σ sγ sΔ)
  apply IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    hf.aestronglyMeasurable 812
  filter_upwards [self_mem_ae_restrict measurableSet_Icc] with t ht
  have ht0:0≤t := (show 0≤sevenTGrid n by unfold sevenTGrid;positivity).trans ht.1
  have hn' : (n:ℝ)+1≤24 := by exact_mod_cast (show n+1≤24 by omega)
  have ht1:t≤1 := by
    have he := ht.2
    unfold sevenTGrid at he
    push_cast at he
    linarith only [hn',he]
  have hsq:t^2≤1:=by nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  have hh := actualKTotal_range (n+1) σ sγ sΔ t
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg t) hh.1)]
  have h := mul_le_mul_of_nonneg_right hsq hh.1
  linarith only [hh.2,h]

/-- Exact finite, nonnegative double-integral upper bound with the
original t/k bins. No new numerical certificate is needed. -/
theorem actualSevenFailureUpper_lintegral (σ sγ sΔ:ℝ) :
    ENNReal.ofReal (actualSevenFailureUpper σ sγ sΔ) =
      ENNReal.ofReal (2/820:ℝ) * ∑ n∈Finset.range 24,
        ∫⁻ t in Ioc (sevenTGrid n) (sevenTGrid (n+1)),
          ENNReal.ofReal (t^2) * ∑ k∈Finset.range 288,
            ∫⁻ κ in Ioc (sevenKGrid k) (sevenKGrid (k+1)),
              ENNReal.ofReal (812-actualParamMixture (n+1) k σ sγ sΔ t κ) := by
  unfold actualSevenFailureUpper
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2/820)]
  rw [ENNReal.ofReal_sum_of_nonneg (fun n hn=>intervalIntegral.integral_nonneg
    (sevenTGrid_mono n) (fun t _=>mul_nonneg (sq_nonneg t) (actualKTotal_range (n+1) σ sγ sΔ t).1))]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [intervalIntegral.integral_of_le (sevenTGrid_mono n)]
  rw [ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (sevenTGrid_mono n)).mp
      (actualTIntegrable n (Finset.mem_range.mp hn) σ sγ sΔ))]
  · apply lintegral_congr
    intro t
    rw [actualKTotal_lintegral, ENNReal.ofReal_mul (sq_nonneg t)]
  · filter_upwards with t
    exact mul_nonneg (sq_nonneg t) (actualKTotal_range (n+1) σ sγ sΔ t).1

#print axioms actualKCell_lintegral
#print axioms actualKTotal_lintegral
#print axioms actualSevenFailureUpper_lintegral
end
end ChapterSixVolume
