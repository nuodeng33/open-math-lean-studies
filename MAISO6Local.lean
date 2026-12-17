module

public import MAISO6Chart
public import MAISO6Tube

@[expose] public section

/-! Two-sided local small-ball estimates for finite-dimensional strict
submersions. They hold in every sufficiently small parameter neighborhood. -/
namespace MAIS.O6
noncomputable section
open MeasureTheory Filter Topology Module Metric Set
open scoped NNReal ENNReal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

def tubeMass (D : E →L[ℝ] F) (A : F →L[ℝ] E) (R : ℝ) :=
  (μ (tube D A R 1)).toReal

omit [BorelSpace E] [FiniteDimensional ℝ F] in
theorem tube_finite (D : E →L[ℝ] F) (A : F →L[ℝ] E) (R t : ℝ) :
    μ (tube D A R t) ≠ ∞ := by
  exact ((measure_mono (tube_bound D A R t)).trans_lt measure_ball_lt_top).ne

omit [BorelSpace E] [FiniteDimensional ℝ F] in
theorem tube_pos (D : E →L[ℝ] F) (A : F →L[ℝ] E) {R : ℝ} (hR : 0 < R) :
    0 < tubeMass μ D A R := by
  exact ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds μ
    (tube_nhds D A hR zero_lt_one)).ne' (tube_finite μ D A R 1)

theorem tube_scale (D : E →L[ℝ] F) (A : F →L[ℝ] E) (h : ∀ y, D (A y) = y)
    {R t : ℝ} (ht : 0 < t) :
    (μ (tube D A R t)).toReal = t ^ finrank ℝ F * tubeMass μ D A R := by
  rw [tube_volume D A μ h ht,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg ht.le _)]
  rfl

def residualSet (f : E → F) (w : E) (V : Set E) (t : ℝ) := {x ∈ V | ‖f x - f w‖ < t}

theorem submersion_volume {f : E → F} {D : E →L[ℝ] F} {w : E}
    (h : HasStrictFDerivAt f D w) (hs : Function.Surjective D) :
    ∃ U ∈ 𝓝 w, ∀ V ∈ 𝓝 w, V ⊆ U → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      a * t ^ finrank ℝ F ≤ (μ (residualSet f w V t)).toReal ∧
      (μ (residualSet f w V t)).toReal ≤ b * t ^ finrank ℝ F := by
  obtain ⟨A,g,hr,hg,h0,hlin⟩ := straighten h hs
  obtain ⟨W,hW,hh⟩ := straight_volume μ hg
  have hpre : g ⁻¹' tube D A 1 1 ∈ 𝓝 w := by
    exact hg.continuousAt.preimage_mem_nhds (by rw [h0];exact tube_nhds D A one_pos one_pos)
  let U := W ∩ g ⁻¹' tube D A 1 1 ∩ ball w 1
  refine ⟨U,inter_mem (inter_mem hW hpre) (ball_mem_nhds _ one_pos),?_⟩
  intro V hV hsub
  haveI := FiniteDimensional.complete ℝ E
  have hgi : g '' V ∈ 𝓝 0 := by
    have ht := hg.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr (fun y => ⟨y,rfl⟩))
    rw [h0] at ht
    rw [← ht]
    exact image_mem_map hV
  obtain ⟨s,hs',hball⟩ := Metric.mem_nhds_iff.mp hgi
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), s/2 + ‖A‖*t < s := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    have hc : Continuous (fun t : ℝ => s/2 + ‖A‖*t) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by dsimp;linarith))
  refine ⟨tubeMass μ D A (s/2) / 2, 2 * tubeMass μ D A 1,
    half_pos (tube_pos μ D A (half_pos hs')),mul_pos two_pos (tube_pos μ D A one_pos),?_⟩
  filter_upwards [he,eventually_mem_nhdsWithin] with t hsmall hpos
  have ht : 0 < t := hpos
  let T := residualSet f w V t
  have hgT : g '' T ⊆ tube D A 1 t := by
    rintro _ ⟨x,hx,rfl⟩
    have ht' : g x ∈ tube D A 1 1 := (hsub hx.1).1.2
    exact ⟨ht'.1,by rw [hlin];exact hx.2⟩
  have htT : tube D A (s/2) t ⊆ g '' T := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hball (ball_subset_ball hsmall.le (tube_bound D A _ _ hy))
    exact ⟨x,⟨hx,by rw [←hlin];exact hy.2⟩,rfl⟩
  obtain ⟨hi,lo⟩ := hh T (fun _ hx => (hsub hx.1).1.1)
  have hf : μ T ≠ ∞ :=
    ((measure_mono (show T ⊆ ball w 1 from fun _ hx => (hsub hx.1).2)).trans_lt
      measure_ball_lt_top).ne
  have hl := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hf) ((measure_mono htT).trans hi)
  have hu := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (tube_finite μ D A 1 t))
    (lo.trans (mul_le_mul_of_nonneg_left (measure_mono hgT) bot_le))
  rw [tube_scale μ D A hr ht,ENNReal.toReal_mul] at hl
  rw [ENNReal.toReal_mul,tube_scale μ D A hr ht] at hu
  norm_num at hl hu
  change _ ≤ (μ T).toReal ∧ (μ T).toReal ≤ _
  constructor <;> linarith

#print axioms submersion_volume
end
end MAIS.O6
