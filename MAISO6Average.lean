module

public import MAISO6Plane
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

/-! Bound an integral on the whole parameter space by a mean over
translations in prescribed directions. This avoids dimension-dependent
basis normalizations. -/
namespace MAIS.O6
noncomputable section
open MeasureTheory Filter Topology Module Metric Set
open scoped NNReal ENNReal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {f : E → ℝ≥0∞} {R : ℝ}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem shift_ball (z : E) (R : ℝ) {ρ : ℝ} (hz : ‖z‖ ≤ ρ) :
    (∫⁻ w in ball 0 R, f w ∂μ) ≤ ∫⁻ w in ball 0 (R+ρ), f (w+z) ∂μ := by
  rw [← lintegral_indicator measurableSet_ball,←lintegral_indicator measurableSet_ball,
    ← lintegral_add_right_eq_self (μ:=μ) ((ball 0 R).indicator f) z]
  apply lintegral_mono
  intro w
  dsimp only
  by_cases hw : w+z ∈ ball (0:E) R
  · have hw' : w ∈ ball (0:E) (R+ρ) := by
      rw [mem_ball,dist_zero_right] at hw ⊢
      exact (norm_le_norm_sub_add w (-z)).trans_lt
        (by simpa only [sub_neg_eq_add,norm_neg] using add_lt_add_of_lt_of_le hw hz)
    rw [indicator_of_mem hw,indicator_of_mem hw']
  · rw [indicator_of_notMem hw]
    exact bot_le

theorem average_shift (u : E) (R : ℝ) (hf : Measurable f) {ρ : ℝ} (hu : ‖u‖ ≤ ρ) :
    (∫⁻ w in ball 0 R, f w ∂μ) ≤
      ∫⁻ w in ball 0 (R+ρ), ∫⁻ t in Icc (0:ℝ) 1, f (w+t • u) ∂volume ∂μ := by
  have hm : Measurable (Function.uncurry (fun w : E => fun t : ℝ => f (w + t • u))) :=
    hf.comp (continuous_fst.add (continuous_snd.smul continuous_const)).measurable
  rw [lintegral_lintegral_swap hm.aemeasurable]
  calc
    _ = ∫⁻ _t in Icc (0:ℝ) 1, ∫⁻ w in ball 0 R, f w ∂μ := by
      rw [setLIntegral_const,Real.volume_Icc]
      simp
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact shift_ball μ (f:=f) (t • u) R (by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hu)

theorem average_plane (u v : E) (R : ℝ) (hf : Measurable f) {ρ : ℝ}
    (hu : ‖u‖ ≤ ρ) (hv : ‖v‖ ≤ ρ) :
    (∫⁻ w in ball 0 R, f w ∂μ) ≤
    ∫⁻ w in ball 0 (R+ρ+ρ), ∫⁻ y in Icc (0:ℝ) 1, ∫⁻ x in Icc (0:ℝ) 1,
      f (w+y • v+x • u) ∂volume ∂volume ∂μ := by
  have hm : Measurable (Function.uncurry (fun w : E => fun t : ℝ => f (w + t • u))) :=
    hf.comp (continuous_fst.add (continuous_snd.smul continuous_const)).measurable
  exact (average_shift μ u R hf hu).trans (average_shift μ v (R+ρ)
    (hm.lintegral_prod_right (ν:=volume.restrict (Icc (0:ℝ) 1))) hv)

#print axioms average_plane
end
end MAIS.O6
