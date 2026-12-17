module

public import MAISDecayCharts
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! A one-dimensional comparison principle with local integrable control.
An a.e. derivative sign by itself would be insufficient. -/
namespace MAIS.Decay
noncomputable section
open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal

private theorem cover_exception {b δ : ℝ} {w : ℝ → ℝ} (hb : 0 ≤ b)
    (hw : IntegrableOn w (Icc 0 b)) (hn : ∀ t, 0 ≤ w t)
    {S : Set ℝ} (hS : volume S = 0) (hδ : 0 < δ) :
    ∃ U ⊇ S, IsOpen U ∧ (∫ t in (0:ℝ)..b, U.indicator w t) < δ := by
  let μ := volume.restrict (Ioc (0:ℝ) b)
  let ν := μ.withDensity (fun t => ENNReal.ofReal (w t))
  have hi : Integrable w μ := hw.mono_set Ioc_subset_Icc_self
  have hi' : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    unfold ν
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
    exact ENNReal.ofReal_lt_top
  have h0 : ν S = 0 := withDensity_absolutelyContinuous _ _
    (Measure.absolutelyContinuous_restrict hS)
  obtain ⟨U,hSU,ho,hl⟩ := S.exists_isOpen_lt_of_lt (ENNReal.ofReal δ)
    (show ν S < _ by rw [h0]; exact ENNReal.ofReal_pos.mpr hδ)
  refine ⟨U,hSU,ho,?_⟩
  apply (ENNReal.ofReal_lt_ofReal_iff hδ).mp
  rw [intervalIntegral.integral_of_le hb]
  change ENNReal.ofReal (∫ t, U.indicator w t ∂μ) < _
  rw [integral_indicator ho.measurableSet,
    ofReal_integral_eq_lintegral_ofReal hi.integrableOn (Eventually.of_forall hn),
    ← withDensity_apply _ ho.measurableSet]
  exact hl

/-- If h can only increase locally by at most an integral of nonnegative w,
its a.e. nonpositive derivative implies h(b) ≤ h(0). Cover exceptional times
by an open set cheap for w dt, then use the minimum of a tilted primitive. -/
theorem descent_of_ae {b : ℝ} {h w : ℝ → ℝ} (hb : 0 ≤ b)
    (hc : ContinuousOn h (Icc 0 b))
    (hw : IntegrableOn w (Icc 0 b)) (hn : ∀ t, 0 ≤ w t)
    (hi : ∀ t ∈ Ico 0 b, ∀ᶠ s in 𝓝[>] t, h s - h t ≤ ∫ u in t..s, w u)
    (hd : ∀ᵐ t : ℝ, t ∈ Ioo 0 b → ∃ a ≤ 0, HasDerivAt h a t) :
    h b ≤ h 0 := by
  by_contra! hfit
  let δ := (h b - h 0) / (b+1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hfit) (by linarith)
  have hd' : ∀ᵐ t : ℝ, t ∈ Ico 0 b → ∃ a ≤ 0, HasDerivAt h a t := by
    have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
    filter_upwards [h0,hd] with t ht he hu
    exact he ⟨lt_of_le_of_ne hu.1 (Ne.symm ht),hu.2⟩
  obtain ⟨U,hU,ho,hl⟩ := cover_exception hb hw hn (ae_iff.mp hd') hδ
  let W := U.indicator w
  let A := fun s : ℝ => ∫ u in (0:ℝ)..s, W u
  let L := fun s : ℝ => h s - δ*s - A s
  have hiW : IntegrableOn W (Icc 0 b) := hw.indicator ho.measurableSet
  have hiA (t) (ht : t ∈ Icc 0 b) : IntervalIntegrable W volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hiW.mono_set (Icc_subset_Icc_right ht.2))
  have hcA : ContinuousOn A (Icc 0 b) := by
    rw [← uIcc_of_le hb]
    exact intervalIntegral.continuousOn_primitive_interval (by rw [uIcc_of_le hb]; exact hiW)
  have hcL : ContinuousOn L (Icc 0 b) :=
    (hc.sub (continuousOn_const.mul continuousOn_id)).sub hcA
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hb) hcL
  have ht' : t < b := by
    apply lt_of_le_of_ne ht.2
    intro he
    have hc0 : L t ≤ L 0 := hm (left_mem_Icc.mpr hb)
    rw [he] at hc0
    have hA0 : A 0 = 0 := by simp [A]
    have hδ' : δ*(b+1) = h b - h 0 := div_mul_cancel₀ _ (by linarith)
    change A b < δ at hl
    dsimp only [L] at hc0
    rw [hA0] at hc0
    linarith
  have hnb : ∀ᶠ s in 𝓝[>] t, t < s ∧ s < b := by
    filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds ht' : Iio b ∈ 𝓝 t).filter_mono
      nhdsWithin_le_nhds] with s hs hs'
    exact ⟨hs,hs'⟩
  have hdL : ∀ᶠ s in 𝓝[>] t, L s < L t := by
    by_cases hu : t ∈ U
    · obtain ⟨d,hd,hdU⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
        (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hu))
      filter_upwards [hnb,hi t ⟨ht.1,ht'⟩, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (show t < d from hd))] with s hs hx hsd
      have he : A s - A t = ∫ u in t..s, w u := by
        unfold A
        rw [intervalIntegral.integral_interval_sub_left
          (hiA s ⟨ht.1.trans hs.1.le,hs.2.le⟩) (hiA t ht)]
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hs.1.le]
        intro u h
        apply Set.indicator_of_mem
        rcases h.1.eq_or_lt with hh|hh
        · exact hh ▸ hu
        · exact hdU ⟨hh,h.2.trans_lt hsd⟩
      dsimp only [L]
      linarith [mul_lt_mul_of_pos_left hs.1 hδ]
    · have hd0 : ∃ a ≤ 0, HasDerivAt h a t := by
        by_contra hn'
        exact hu (hU fun hf => hn' (hf ⟨ht.1,ht'⟩))
      obtain ⟨a,ha,hd0⟩ := hd0
      have hslope := (hasDerivAt_iff_tendsto_slope.mp hd0).mono_left (nhdsGT_le_nhdsNE t)
      filter_upwards [hnb, hslope.eventually (gt_mem_nhds (ha.trans_lt hδ))] with s hs hx
      have he : 0 ≤ A s - A t := by
        unfold A
        rw [intervalIntegral.integral_interval_sub_left
          (hiA s ⟨ht.1.trans hs.1.le,hs.2.le⟩) (hiA t ht)]
        exact intervalIntegral.integral_nonneg hs.1.le fun u _ => indicator_nonneg (fun t _ => hn t) u
      change slope h t s < δ at hx
      rw [slope_def_field,div_lt_iff₀ (sub_pos.mpr hs.1)] at hx
      dsimp only [L]
      linarith
  obtain ⟨s,hs,hs'⟩ := (hnb.and hdL).exists
  exact hs'.not_ge (hm (show s ∈ Icc 0 b from ⟨ht.1.trans hs.1.le,hs.2.le⟩))


variable {W I : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [Finite I]

/-- A compact path selecting finitely many smooth charts has local chord
bounds with one constant. Charts need only be smooth at path points. -/
theorem compact_chart_control {g : W → ℝ} (F : I → W → ℝ) {x : ℝ → W} {b : ℝ}
    (hc : ContinuousOn x (Icc 0 b)) (hg : ContinuousOn (g ∘ x) (Icc 0 b))
    (hd : ∀ i t, t ∈ Icc 0 b → ContDiffAt ℝ 1 (F i) (x t))
    (he : ∀ z, ∃ i, g z = F i z) :
    ∃ K : ℝ≥0, ∀ t ∈ Ico 0 b, ∀ᶠ s in 𝓝[>] t,
      g (x s) - g (x t) ≤ K * ‖x s - x t‖ := by
  have hb (i : I) : BddAbove ((fun t => ‖fderiv ℝ (F i) (x t)‖₊) '' Icc 0 b) := by
    have hci : ContinuousOn (fun t => fderiv ℝ (F i) (x t)) (Icc 0 b) :=
      fun t ht => ((hd i t ht).fderiv_right (m:=0) (by simp) |>.continuousAt).comp_continuousWithinAt (hc t ht)
    exact (isCompact_Icc.image_of_continuousOn hci.nnnorm).bddAbove
  choose C hC using hb
  obtain ⟨D,hD⟩ := (Set.finite_range C).bddAbove
  let K := D + 1
  refine ⟨K,fun t ht => ?_⟩
  have hlt : t ∈ Icc (0:ℝ) b := ⟨ht.1,ht.2.le⟩
  have hl : 𝓝[>] t ≤ 𝓝[Icc 0 b] t := by
    apply le_inf nhdsWithin_le_nhds
    apply le_principal_iff.mpr
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds ht.2)] with s hs hs'
    exact ⟨ht.1.trans (le_of_lt hs),le_of_lt hs'⟩
  have hc' := (hc t hlt).mono_left hl
  have ha : ∀ᶠ s in 𝓝[>] t, ∀ i, g (x s) = F i (x s) →
      g (x s) - g (x t) ≤ K * ‖x s - x t‖ := by
    apply eventually_all.mpr
    intro i
    by_cases hgi : g (x t) = F i (x t)
    · have hK : ‖fderiv ℝ (F i) (x t)‖₊ < K :=
        lt_of_le_of_lt ((hC i (mem_image_of_mem _ hlt)).trans (hD (mem_range_self i)))
          (lt_add_one D)
      obtain ⟨U,hU,hu⟩ := (hd i t hlt).exists_lipschitzOnWith_of_nnnorm_lt K hK
      filter_upwards [hc' hU] with s hs hi
      rw [hi,hgi]
      exact (le_abs_self _).trans (hu.norm_sub_le hs (mem_of_mem_nhds hU))
    · have hne := ((hg t hlt).mono_left hl).sub ((hd i t hlt).continuousAt.tendsto.comp hc')
      filter_upwards [hne.eventually (eventually_ne_nhds (sub_ne_zero.mpr hgi))] with s hs hi
      exact (hs (sub_eq_zero.mpr hi)).elim
  filter_upwards [ha] with s hs
  obtain ⟨i,hi⟩ := he (x s)
  exact hs i hi

#print axioms descent_of_ae
#print axioms compact_chart_control
end
end MAIS.Decay
