module

public import CostTransport.Crossing

@[expose] public section
namespace MultiplicationBudget.CostTransport
open ReverseBounds StableProfiles CostFlatness Finset MeasureTheory Filter
noncomputable section

variable {J : Set ℝ} {δ : ℝ} {μ : Measure ℝ} {π : Measure (ℝ × ℝ)}

lemma length (hJ : MeasurableSet J) :
    uniform.real J = volume.real (J ∩ Set.Icc (0:ℝ) 2)/2 := by
  have h : J ∩ segment =ᵐ[volume] J ∩ Set.Icc (0:ℝ) 2 := by
    filter_upwards [Ioc_ae_eq_Icc (μ := volume) (a := (0:ℝ)) (b := 2)] with v hv
    exact and_congr_right' hv
  rw [←measureReal_congr h,measureReal_def,uniform,smul_apply,Measure.restrict_apply hJ,
    smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2),
    measureReal_def]
  ring

lemma window_cap (J : Set ℝ) (pos : 0 < δ) : uniform.real (window J δ) ≤ δ := by
  rw [length (show MeasurableSet (window J δ) from measurableSet_Icc)]
  apply le_trans (div_le_div_of_nonneg_right
    (measureReal_mono (μ := volume) (Set.inter_subset_left (s := window J δ))
    (by rw [window,Real.volume_Icc];exact ENNReal.ofReal_ne_top)) (by norm_num))
  rw [window,Real.volume_real_Icc,max_eq_left (by linarith)]
  linarith

lemma cut_bound (h : Coupling μ uniform π) (hJ : IsLowerSet J) (pos : 0 < δ) :
    |μ.real J-uniform.real J| ≤ δ + (∫ p, gap p ∂π)/δ := by
  let := h.probability
  have A := hJ.ordConnected.measurableSet
  have B : MeasurableSet (window J δ) := measurableSet_Icc
  have i₁ : Integrable ((Prod.fst ⁻¹' J).indicator (1 : ℝ × ℝ → ℝ)) π := (integrable_const (1:ℝ) (μ := π)).indicator (measurable_fst A)
  have i₂ : Integrable ((Prod.snd ⁻¹' J).indicator (1 : ℝ × ℝ → ℝ)) π := (integrable_const (1:ℝ) (μ := π)).indicator (measurable_snd A)
  have i₃ : Integrable ((Prod.snd ⁻¹' window J δ).indicator (1 : ℝ × ℝ → ℝ)) π := (integrable_const (1:ℝ) (μ := π)).indicator (measurable_snd B)
  have cmp := integral_mono (i₁.sub i₂).abs (i₃.add (h.finite.div_const δ)) (crossing hJ pos)
  have bound : |∫ p, (Prod.fst ⁻¹' J).indicator (1 : ℝ × ℝ → ℝ) p -
      (Prod.snd ⁻¹' J).indicator (1 : ℝ × ℝ → ℝ) p ∂π| ≤
      ∫ p, (Prod.snd ⁻¹' window J δ).indicator (1 : ℝ × ℝ → ℝ) p + gap p/δ ∂π :=
    abs_integral_le_integral_abs.trans cmp
  rw [integral_sub i₁ i₂,integral_add i₃ (h.finite.div_const δ),integral_div,
    integral_indicator_one (measurable_fst A),integral_indicator_one (measurable_snd A),
    integral_indicator_one (measurable_snd B)] at bound
  rw [measureReal_def,measureReal_def,measureReal_def,
    ←Measure.map_apply measurable_fst A,←Measure.map_apply measurable_snd A,
    ←Measure.map_apply measurable_snd B,h.source,h.target] at bound
  exact bound.trans (add_le_add_left (window_cap J pos) _)

end
end MultiplicationBudget.CostTransport
