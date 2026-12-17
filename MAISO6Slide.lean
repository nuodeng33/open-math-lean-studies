module

public import MAISO6Select

@[expose] public section

/-! Transfer a bound along a small translating slice to one on the
physical parameter space. No coordinate Jacobian is required here. -/
namespace MAIS.O6
noncomputable section
open MeasureTheory Filter Metric Set Topology
open scoped ENNReal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]
    {x : E}

def LocalMoment (x : E) (f : E → ℝ≥0∞) :=
  ∃ R : ℝ, 0 < R ∧ (∫⁻ y in ball x R, f y ∂μ) ≠ ∞

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem centered_shift {R : ℝ} (z : E) (hz : ‖z‖ < R/2) (f : E → ℝ≥0∞) :
    (∫⁻ w in ball x (R/2), f w ∂μ) ≤ ∫⁻ w in ball x R, f (w+z) ∂μ := by
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
    ← lintegral_add_right_eq_self (μ:=μ) ((ball x (R/2)).indicator f) z]
  apply lintegral_mono
  intro w
  dsimp only
  by_cases hw : w+z ∈ ball x (R/2)
  · have hw' : w ∈ ball x R := by
      rw [mem_ball] at hw ⊢
      have h := dist_triangle w (w+z) x
      rw [dist_self_add_right] at h
      linarith
    rw [indicator_of_mem hw,indicator_of_mem hw']
  · rw [indicator_of_notMem hw]
    exact bot_le

theorem sliding {R : ℝ} (hR : 0 < R) {T : F → E} (hc : Continuous T) (h0 : T 0 = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ f : E → ℝ≥0∞, Measurable f →
    (∫⁻ w in ball x (R/2), f w ∂μ) ≤
      K * ∫⁻ w in ball x R, ∫⁻ t in ball 0 ρ, f (w + T t) ∂ν ∂μ := by
  have hm : T ⁻¹' ball 0 (R/2) ∈ 𝓝 0 :=
    hc.continuousAt.preimage_mem_nhds (by rw [h0];exact ball_mem_nhds _ (half_pos hR))
  obtain ⟨ρ,hρ,hb⟩ := Metric.mem_nhds_iff.mp hm
  have hp := (Measure.measure_pos_of_mem_nhds ν (ball_mem_nhds 0 hρ)).ne'
  refine ⟨ρ,hρ,(ν (ball 0 ρ))⁻¹,ENNReal.inv_ne_top.mpr hp,?_⟩
  intro f hf
  have hs : Measurable (Function.uncurry (fun w : E => fun t : F => f (w + T t))) :=
    hf.comp (continuous_fst.add (hc.comp continuous_snd)).measurable
  rw [lintegral_lintegral_swap hs.aemeasurable]
  calc
    _ = (ν (ball 0 ρ))⁻¹ *
        (∫⁻ _t in ball 0 ρ, ∫⁻ w in ball x (R/2), f w ∂μ ∂ν) := by
      rw [setLIntegral_const,mul_comm _ (ν _),←mul_assoc,
        ENNReal.inv_mul_cancel hp measure_ball_lt_top.ne,one_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ bot_le
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_ball] with t ht
      apply centered_shift
      simpa only [mem_preimage,mem_ball,dist_zero_right] using hb ht

omit [μ.IsAddHaarMeasure] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem LocalMoment.within {f : E → ℝ≥0∞} (h : LocalMoment μ x f)
    {P : E → Prop} (hP : ∀ᶠ y in 𝓝 x, P y) :
    ∃ R : ℝ, 0 < R ∧ (∫⁻ y in ball x R, f y ∂μ) ≠ ∞ ∧ ∀ y ∈ ball x R, P y := by
  obtain ⟨r,hr,hf⟩ := h
  obtain ⟨s,hs,hb⟩ := Metric.mem_nhds_iff.mp hP
  refine ⟨min r s,lt_min hr hs,?_,fun _ hy => hb (ball_subset_ball (min_le_right r s) hy)⟩
  exact ne_top_of_le_ne_top hf (lintegral_mono_set (ball_subset_ball (min_le_left r s)))

theorem localMoment_of_bound {f : E → ℝ≥0∞} {K : ℝ≥0∞} (hk : K ≠ ∞)
    (hf : ∀ᶠ y in 𝓝 x, f y ≤ K) : LocalMoment μ x f := by
  obtain ⟨R,hR,hb⟩ := Metric.mem_nhds_iff.mp hf
  refine ⟨R,hR,ne_top_of_le_ne_top (ENNReal.mul_ne_top hk (show μ (ball x R) ≠ ∞ from measure_ball_lt_top.ne)) ?_⟩
  rw [←setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  exact hb hy

#print axioms sliding
#print axioms localMoment_of_bound
end
end MAIS.O6
