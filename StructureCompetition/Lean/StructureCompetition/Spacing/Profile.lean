module

public import StructureCompetition.Spacing.Core

/-!
# The reciprocal density and its cumulative integral

The mean value theorem is used on each individual interval. Its
witness lies on the very interval quantified over by the local law,
so no differentiability of the marginal cost is required.
-/

@[expose] public section

namespace StructureCompetition.Spacing

open Filter Topology Set MeasureTheory

noncomputable def cumulative (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, (g t)⁻¹
noncomputable def total (g : ℝ → ℝ) : ℝ := cumulative g 1
noncomputable def distribution (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  cumulative g (min 1 (max 0 x))

@[simp] lemma cumulative_zero (g : ℝ → ℝ) : cumulative g 0 = 0 := by simp [cumulative]

structure Positive (g : ℝ → ℝ) : Prop where
  pos : ∀ x ∈ Icc (0:ℝ) 1, 0 < g x
  cont : ContinuousOn g (Icc 0 1)

lemma unit_left : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
lemma unit_right : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩

namespace Positive

variable {g : ℝ → ℝ} (h : Positive g)
include h

lemma bounds : ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ x ∈ Icc (0:ℝ) 1, m ≤ g x ∧ g x ≤ M := by
  obtain ⟨a, ha, hl⟩ := isCompact_Icc.exists_isMinOn ⟨0, unit_left⟩ h.cont
  obtain ⟨b, hb, hu⟩ := isCompact_Icc.exists_isMaxOn ⟨0, unit_left⟩ h.cont
  exact ⟨g a, g b, h.pos _ ha, h.pos _ hb, fun _ hx => ⟨hl hx, hu hx⟩⟩

lemma reciprocal : ContinuousOn (fun x => (g x)⁻¹) (Icc (0:ℝ) 1) :=
  h.cont.inv₀ (fun x hx => (h.pos x hx).ne')

lemma int {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun z => (g z)⁻¹) volume x y :=
  (h.reciprocal.mono (uIcc_subset_Icc hx hy)).intervalIntegrable

lemma sub_cumulative {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    cumulative g y - cumulative g x = ∫ t in x..y, (g t)⁻¹ :=
  intervalIntegral.integral_interval_sub_left (h.int unit_left hy) (h.int unit_left hx)

lemma mean {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hxy : x ≤ y) :
    ∃ z ∈ Icc x y, z ∈ Icc (0:ℝ) 1 ∧
      (cumulative g y - cumulative g x) * g z = y - x := by
  have hsub := uIcc_subset_Icc hx hy
  have h1 : IntervalIntegrable (fun _ => (1:ℝ)) volume x y := intervalIntegrable_const
  obtain ⟨z, hz, he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg
    (h.reciprocal.mono hsub) h1 (fun _ _ => zero_le_one)
  refine ⟨z, by rwa [uIcc_of_le hxy] at hz, hsub hz, ?_⟩
  simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at he
  rw [h.sub_cumulative hx hy, he]
  have hp := h.pos _ (hsub hz)
  field_simp

lemma strict : StrictMonoOn (cumulative g) (Icc (0:ℝ) 1) := by
  intro x hx y hy hxy
  obtain ⟨z, _, hz, he⟩ := h.mean hx hy hxy.le
  have hp := h.pos _ hz
  by_contra! he'
  have hle := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he') hp.le
  linarith

lemma total_pos : 0 < total g := by
  simpa only [total, cumulative_zero] using h.strict unit_left unit_right zero_lt_one

lemma cumulative_cont : ContinuousOn (cumulative g) (Icc (0:ℝ) 1) := by
  have hint : IntegrableOn (fun x => (g x)⁻¹) (uIcc 0 1) volume := by
    rw [uIcc_of_le zero_le_one]
    exact h.reciprocal.integrableOn_Icc
  have hp := intervalIntegral.continuousOn_primitive_interval hint
  rw [uIcc_of_le zero_le_one] at hp
  exact hp

lemma exists_cut {u : ℝ} (hu : u ∈ Icc 0 (total g)) :
    ∃ x ∈ Icc (0:ℝ) 1, cumulative g x = u := by
  refine intermediate_value_Icc zero_le_one h.cumulative_cont ?_
  rw [cumulative_zero]
  exact hu

lemma cumulative_control {m : ℝ} (hm : ∀ z ∈ Icc (0:ℝ) 1, m ≤ g z)
    {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |cumulative g y - cumulative g x| * m ≤ |y-x| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm y x]
    exact this hy hx (le_of_not_ge hxy)
  obtain ⟨z, _, hz, he⟩ := h.mean hx hy hxy
  rw [abs_of_nonneg (sub_nonneg.mpr (h.strict.monotoneOn hx hy hxy)),
    abs_of_nonneg (sub_nonneg.mpr hxy)]
  exact (mul_le_mul_of_nonneg_left (hm _ hz)
    (sub_nonneg.mpr (h.strict.monotoneOn hx hy hxy))).trans_eq he

end Positive

/-- The two endpoint limits of the integral need only provide one
bracketing pair. This accommodates an infinite upper limit at c₀. -/
structure Family (c₀ : ℝ) (G : ℝ → ℝ → ℝ) : Prop where
  pos : ∀ c > c₀, ∀ x ∈ Icc (0:ℝ) 1, 0 < G c x
  cont : ContinuousOn (Function.uncurry G) (Ioi c₀ ×ˢ Icc 0 1)
  mono : ∀ x ∈ Icc (0:ℝ) 1, MonotoneOn (fun c => G c x) (Ioi c₀)
  anti : StrictAntiOn (fun c => total (G c)) (Ioi c₀)
  above : ∃ c > c₀, 1 < total (G c)
  below : ∃ c > c₀, total (G c) < 1

namespace Family

variable {c₀ : ℝ} {G : ℝ → ℝ → ℝ} (h : Family c₀ G)
include h

lemma positive {c : ℝ} (hc : c₀ < c) : Positive (G c) :=
  ⟨h.pos c hc, h.cont.comp (continuousOn_const.prodMk continuousOn_id)
    (fun _ hx => ⟨hc, hx⟩)⟩

lemma total_cont : ContinuousOn (fun c => total (G c)) (Ioi c₀) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let f : Ioi c₀ → ℝ → ℝ := fun c x => (G c.val (min 1 (max 0 x)))⁻¹
  have hm (x : ℝ) : min 1 (max 0 x) ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hf : Continuous (Function.uncurry f) := by
    have hc : Continuous (fun u : Ioi c₀ × ℝ => G u.1.val (min 1 (max 0 u.2))) :=
      h.cont.comp_continuous ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_const.min (continuous_const.max continuous_snd)))
        (fun u => ⟨u.1.property, hm _⟩)
    exact hc.inv₀ (fun u => (h.pos _ u.1.property _ (hm _)).ne')
  have hF := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hf 0 1
  refine hF.congr (fun c => intervalIntegral.integral_congr ?_)
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  simp only [f, max_eq_right hx.1, min_eq_right hx.2]

theorem exists_unique_level : ∃! c, c₀ < c ∧ total (G c) = 1 := by
  obtain ⟨a, ha, ha'⟩ := h.above
  obtain ⟨b, hb, hb'⟩ := h.below
  have hab : a ≤ b := by
    by_contra! h'
    have := h.anti hb ha h'
    linarith
  have hc := h.total_cont.mono (show Icc a b ⊆ Ioi c₀ from fun _ hx => ha.trans_le hx.1)
  obtain ⟨c, hmem, h₁⟩ := intermediate_value_Icc' hab hc (show (1:ℝ) ∈ Icc _ _ from ⟨hb'.le, ha'.le⟩)
  have hc₀ : c₀ < c := ha.trans_le hmem.1
  exact ⟨c, ⟨hc₀, h₁⟩, fun d hd => h.anti.injOn hd.1 hc₀ (hd.2.trans h₁.symm)⟩

/-- Both prefix and suffix masses decrease with the level. -/
lemma sub_cumulative_anti {c d x y : ℝ} (hc : c₀ < c) (hcd : c ≤ d)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hxy : x ≤ y) :
    cumulative (G d) y - cumulative (G d) x ≤
      cumulative (G c) y - cumulative (G c) x := by
  have hd := hc.trans_le hcd
  rw [(h.positive hd).sub_cumulative hx hy, (h.positive hc).sub_cumulative hx hy]
  apply intervalIntegral.integral_mono_on hxy ((h.positive hd).int hx hy) ((h.positive hc).int hx hy)
  intro z hz
  have hz' := Icc_subset_Icc hx.1 hy.2 hz
  simpa only [one_div] using one_div_le_one_div_of_le (h.pos _ hc _ hz') (h.mono _ hz' hc hd hcd)

end Family

end StructureCompetition.Spacing
