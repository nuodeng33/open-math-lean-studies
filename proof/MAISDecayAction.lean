module

public import MAISDecayQuotient

@[expose] public section

/-! A bulk energy-action comparison on arbitrary positive subintervals. -/
namespace MAIS.Decay
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal

/-- An arbitrary subinterval variant, extending constantly to earlier times. -/
theorem descent_between {a b : ℝ} {h w : ℝ → ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : ContinuousOn h (Icc a b))
    (hw : IntegrableOn w (Icc 0 b)) (hn : ∀ t, 0 ≤ w t)
    (hi : ∀ t ∈ Ico a b, ∀ᶠ s in 𝓝[>] t, h s - h t ≤ ∫ u in t..s, w u)
    (hd : ∀ᵐ t : ℝ, t ∈ Ioo a b → ∃ d ≤ 0, HasDerivAt h d t) :
    h b ≤ h a := by
  let f := fun t => h (max a t)
  have hcf : ContinuousOn f (Icc 0 b) :=
    hc.comp ((continuous_const.max continuous_id).continuousOn)
      (fun _ ht => ⟨le_max_left _ _,max_le hab ht.2⟩)
  suffices f b ≤ f 0 by simpa [f,max_eq_right hab,max_eq_left ha] using this
  apply descent_of_ae (ha.trans hab) hcf hw hn
  · intro t ht
    by_cases ht' : t < a
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht'),self_mem_nhdsWithin] with s hs hs'
      have hsa : s ≤ a := le_of_lt hs
      simp only [f,max_eq_left ht'.le,max_eq_left hsa,sub_self]
      exact intervalIntegral.integral_nonneg (le_of_lt hs') fun u _ => hn u
    · filter_upwards [hi t ⟨not_lt.mp ht',ht.2⟩,self_mem_nhdsWithin] with s hs hs'
      have hsa := (not_lt.mp ht').trans (le_of_lt hs')
      simpa only [f,max_eq_right (not_lt.mp ht'),max_eq_right hsa] using hs
  · have h0 : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff]
    filter_upwards [h0,hd] with t ht hd' hu
    rcases ht.lt_or_gt with hlt|hgt
    · refine ⟨0,le_rfl,(hasDerivAt_const t (h a)).congr_of_eventuallyEq ?_⟩
      filter_upwards [gt_mem_nhds hlt] with s hs
      exact congrArg h (max_eq_left (le_of_lt hs))
    · obtain ⟨d,he,hi⟩ := hd' ⟨hgt,hu.2⟩
      refine ⟨d,he,hi.congr_of_eventuallyEq ?_⟩
      filter_upwards [lt_mem_nhds hgt] with s hs
      exact congrArg h (max_eq_right (le_of_lt hs))

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
variable {r : ℝ} {x v : ℝ → Weights ι G} {a b : ℝ}

/-- Apply the chart argument to F(x(t)) plus the primitive of an
arbitrary integrable charge d. Only a.e. differentiation is required. -/
theorem IsClarkeFlow.action (h : IsClarkeFlow r x v) (ha : 0 ≤ a) (hab : a ≤ b)
    {f : Weights ι G → ℝ} {d : ℝ → ℝ} (hd : IntegrableOn d (Icc 0 b))
    (hc : ContinuousOn (f ∘ x) (Icc 0 b)) (K : ℝ≥0)
    (hK : ∀ t ∈ Ico a b, ∀ᶠ s in 𝓝[>] t, f (x s) - f (x t) ≤ K * ‖x s - x t‖)
    (hv : ∀ᵐ t : ℝ, t ∈ Ioo a b → ∃ l, HasDerivAt (f ∘ x) l t ∧ l + d t ≤ 0) :
    f (x b) + (∫ t in a..b, d t) ≤ f (x a) := by
  have hb := ha.trans hab
  let D := fun s => ∫ t in (0:ℝ)..s, d t
  have hD (t) (ht : t ∈ Icc 0 b) : IntervalIntegrable d volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hd.mono_set (Icc_subset_Icc_right ht.2))
  have hcD : ContinuousOn D (Icc 0 b) := by
    rw [← uIcc_of_le hb]
    exact intervalIntegral.continuousOn_primitive_interval (by rw [uIcc_of_le hb];exact hd)
  let w (t : ℝ) := (K:ℝ) * ‖v t‖ + ‖d t‖
  have hw : IntegrableOn w (Icc 0 b) :=
    ((h.velocity_integrable hb).norm.const_mul (K:ℝ)).add hd.norm
  have hn (t : ℝ) : 0 ≤ w t := add_nonneg (mul_nonneg K.coe_nonneg (norm_nonneg _)) (norm_nonneg _)
  have heq : (∫ t in a..b, d t) = D b - D a :=
    (intervalIntegral.integral_interval_sub_left (hD _ ⟨hb,le_rfl⟩) (hD a ⟨ha,hab⟩)).symm
  rw [heq, ← add_sub_assoc,sub_le_iff_le_add]
  apply descent_between ha hab ((hc.add hcD).mono (Icc_subset_Icc_left ha)) hw hn
  · intro t ht
    have ht0 := ha.trans ht.1
    filter_upwards [hK t ht, self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds ht.2)] with s hs hu hs'
    have hts : t ≤ s := le_of_lt hu
    have hsb : s ≤ b := le_of_lt hs'
    have hh : Ioc t s ⊆ Icc 0 b := fun _ hw => ⟨ht0.trans hw.1.le,hw.2.trans hsb⟩
    change f (x s) + D s - (f (x t) + D t) ≤ _
    rw [add_sub_add_comm, show D s - D t = _ from intervalIntegral.integral_interval_sub_left
      (hD _ ⟨ht0.trans hts,hsb⟩) (hD _ ⟨ht0,ht.2.le⟩)]
    unfold w
    rw [intervalIntegral.integral_of_le hts,intervalIntegral.integral_of_le hts,
      integral_add (IntegrableOn.mono_set ((h.velocity_integrable hb).norm.const_mul (K:ℝ)) hh)
        (IntegrableOn.mono_set hd.norm hh), integral_const_mul]
    apply add_le_add
    · rw [h.delta ht0 hts] at hs
      exact hs.trans (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) K.coe_nonneg)
    · apply (le_abs_self _).trans
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
  · have hh := (hD b ⟨hb,le_rfl⟩).ae_hasDerivAt_integral
    rw [uIcc_of_le hb] at hh
    filter_upwards [hv,hh] with t hv' hh' ht
    obtain ⟨l,hl,hl'⟩ := hv' ht
    exact ⟨_,hl',hl.add (hh' ⟨ha.trans ht.1.le, ht.2.le⟩ _ ⟨le_rfl,hb⟩)⟩

theorem IsClarkeFlow.energy_drop (h : IsClarkeFlow r x v) (ha : 0 ≤ a) (hab : a ≤ b)
    {d : ℝ → ℝ} (hd : IntegrableOn d (Icc 0 b))
    (hv : ∀ᵐ t : ℝ, t ∈ Ioo a b → d t ≤ sizeSq (v t)) :
    energy r (x b) + (∫ t in a..b, d t) ≤ energy r (x a) := by
  have hx := h.cont.mono (show Icc (0 : ℝ) b ⊆ Ici 0 from fun _ hx => hx.1)
  have H := energy_charts (ι:=ι) (G:=G) r
  have hc := H.cont.comp_continuousOn hx
  obtain ⟨K,hK⟩ := compact_chart_control (chartEnergy r) hx hc
    (fun i _ _ => (H.smooth i).contDiffAt) H.cover
  apply h.action ha hab hd hc K (fun t ht => hK t ⟨ha.trans ht.1,ht.2⟩)
  filter_upwards [h.energy_ae (ha.trans hab),hv] with t ht he hu
  exact ⟨_,ht ⟨ha.trans_lt hu.1,hu.2⟩, by linarith only [he hu]⟩

theorem IsClarkeFlow.energy_antitone (h : IsClarkeFlow r x v) :
    AntitoneOn (fun t => energy r (x t)) (Ici 0) := by
  intro a ha b _ hab
  have hh := h.energy_drop ha hab (d:=fun _ => 0) (by simp)
    (Eventually.of_forall fun t _ => sizeSq_nonneg _)
  simpa using hh

#print axioms IsClarkeFlow.action
#print axioms IsClarkeFlow.energy_antitone
end
end MAIS.Decay
