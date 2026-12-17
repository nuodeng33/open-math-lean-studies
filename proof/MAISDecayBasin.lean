module

public import MAISDecayLength

@[expose] public section

/-! Generic trapping, convergence and attainment of a common minimum
for the original complete Clarke flows. The geometric input is a pointwise
condition, not a convergence or solution-selection assumption. -/
namespace MAIS.Decay
noncomputable section
open Set Filter Topology MeasureTheory

private theorem first_level {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {a t : ℝ} (h : f 0 < a) (ht : 0 ≤ t) (hu : a ≤ f t) :
    ∃ b ≥ 0, f b = a ∧ ∀ s ∈ Icc 0 b, f s ≤ a := by
  let g := fun s => f (max 0 s)
  have hg : Continuous g := hf.comp_continuous (continuous_const.max continuous_id)
    (fun s => show 0 ≤ max 0 s from le_max_left 0 s)
  have h0 : g 0 < a := by simpa [g] using h
  have ht' : a ≤ g t := by simpa [g,max_eq_right ht] using hu
  have hs (s : ℝ) (hs : 0 ≤ s) (hh : a ≤ g s) : ∃ u ∈ Icc 0 s, g u = a :=
    intermediate_value_Icc hs hg.continuousOn ⟨h0.le,hh⟩
  let S := Icc 0 t ∩ {s | g s = a}
  have hc : IsCompact S := isCompact_Icc.inter_right (isClosed_eq hg continuous_const)
  obtain ⟨u,ht1,ht2⟩ := hs t ht ht'
  obtain ⟨b,⟨⟨hb,hb'⟩,he⟩,hbmin⟩ := hc.exists_isMinOn ⟨u,ht1,ht2⟩ continuousOn_id
  change g b = a at he
  refine ⟨b,hb,by simpa [g,max_eq_right hb] using he,?_⟩
  intro s hu'
  suffices g s ≤ a by simpa [g,max_eq_right hu'.1] using this
  by_contra! hh
  obtain ⟨w,hw,hw'⟩ := hs s hu'.1 hh.le
  have hbw : b ≤ w := hbmin (show w ∈ S from ⟨⟨hw.1,hw.2.trans (hu'.2.trans hb')⟩,hw'⟩)
  exact hh.ne (by rw [le_antisymm hu'.2 (hbw.trans hw.2),he])

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
variable {r k R : ℝ} {x v : ℝ → Weights ι G} {y : Weights ι G}

def SlopeBall (r k R : ℝ) (y : Weights ι G) : Prop :=
  ∀ z ∈ Metric.ball y R, energy r y ≤ energy r z ∧
    ∀ w, (∃ p ∈ clarkeHull (energy r) z, ∀ u, p u = -parameterPair w u) →
      k^2 * (energy r z - energy r y) ≤ sizeSq w

theorem SlopeBall.travel (hy : SlopeBall r k R y) (hk : 0 < k)
    (h : IsClarkeFlow r x v) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hz : ∀ t ∈ Icc a b, x t ∈ Metric.ball y R) :
    k/2 * dist (x b) (x a) ≤ Real.sqrt (energy r (x a) - energy r y) := by
  apply h.length_bound ha hab hk (hy (x b) (hz b ⟨hab,le_rfl⟩)).1
  filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp h.inclusion] with t ht hu
  exact (hy _ (hz t ⟨hu.1.le,hu.2.le⟩)).2 _ (ht (ha.trans hu.1.le))

def innerBasin (r k R : ℝ) (y : Weights ι G) : Set (Weights ι G) :=
  {z | k/2 * dist z y + Real.sqrt (energy r z - energy r y) < k/2 * (R/2)}

theorem SlopeBall.trapped (hy : SlopeBall r k R y) (hk : 0 < k) (hR : 0 < R)
    (h : IsClarkeFlow r x v) (h0 : x 0 ∈ innerBasin r k R y) (t : ℝ) (ht : 0 ≤ t) :
    dist (x t) y < R/2 := by
  change k/2 * dist (x 0) y + Real.sqrt (energy r (x 0) - energy r y) < _ at h0
  have hk' : 0 < k/2 := by positivity
  have h0' : dist (x 0) y < R/2 := by
    apply lt_of_mul_lt_mul_left _ hk'.le
    exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans_lt h0
  by_contra! hf
  obtain ⟨b,hb,he,hc⟩ := first_level (f:=fun t => dist (x t) y) ((continuous_id.dist (continuous_const (y:=y))).comp_continuousOn h.cont) h0' ht hf
  have hh := hy.travel hk h le_rfl hb (fun t ht => (hc t ht).trans_lt (half_lt_self hR))
  have hd := mul_le_mul_of_nonneg_left (dist_triangle (x b) (x 0) y) hk'.le
  rw [he,mul_add] at hd
  linarith only [hh,h0,hd]

theorem SlopeBall.gap_tendsto (hy : SlopeBall r k R y) (hk : 0 < k)
    (h : IsClarkeFlow r x v) (hb : ∀ t ≥ 0, x t ∈ Metric.ball y R) :
    Tendsto (fun t => energy r (x t) - energy r y) atTop (𝓝 0) := by
  have hb' (t : ℝ) (ht : 0 ≤ t) := (hy (x t) (hb t ht)).1
  have H : Tendsto (fun t : ℝ => (energy r (x 0) - energy r y) / (k^2*t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by positivity : 0 < k^2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact sub_nonneg.mpr (hb' t ht)
  · filter_upwards [eventually_gt_atTop 0] with t ht
    let d := k^2 * (energy r (x t) - energy r y)
    have hg : ∀ᵐ s : ℝ, s ∈ Ioo 0 t → d ≤ sizeSq (v s) := by
      filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp h.inclusion] with s hs hu
      have he : energy r (x t) ≤ energy r (x s) := h.energy_antitone hu.1.le ht.le hu.2.le
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_right he _) (sq_nonneg k)).trans
        ((hy _ (hb s hu.1.le)).2 _ (hs hu.1.le))
    have hdrop := h.energy_drop le_rfl ht.le
      (d:=fun _ => d) (integrableOn_const isCompact_Icc.measure_lt_top.ne) hg
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hdrop
    unfold d at hdrop
    apply (le_div_iff₀ (by positivity : 0 < k^2*t)).mpr
    linarith only [hb' t ht.le,hdrop]

theorem SlopeBall.basin (hy : SlopeBall r k R y) (hk : 0 < k) (hR : 0 < R) :
    IsOpen (innerBasin r k R y) ∧ y ∈ innerBasin r k R y ∧
    ∀ x v, IsClarkeFlow r x v → x 0 ∈ innerBasin r k R y →
      (∀ t ≥ 0, x t ∈ Metric.ball y R) ∧
      ∃ z ∈ Metric.ball y R, Tendsto x atTop (𝓝 z) ∧
        energy r z = energy r y ∧ IsLocalMin (energy r) z := by
  have hE := (energy_charts (ι:=ι) (G:=G) r).cont
  refine ⟨isOpen_lt ((continuous_const.mul (continuous_id.dist continuous_const)).add
    (hE.sub continuous_const).sqrt) continuous_const,?_,?_⟩
  · simp only [innerBasin,mem_setOf_eq,dist_self,mul_zero,sub_self,Real.sqrt_zero,add_zero]
    positivity
  intro x v h h0
  have hinner := hy.trapped hk hR h h0
  have hb (t : ℝ) (ht : 0 ≤ t) : x t ∈ Metric.ball y R :=
    (hinner t ht).trans (half_lt_self hR)
  have he := hy.gap_tendsto hk h hb
  have hc : CauchySeq x := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    have ht : Tendsto (fun t => Real.sqrt (energy r (x t) - energy r y)) atTop (𝓝 0) := by
      simpa using he.sqrt
    obtain ⟨a,ha,hε'⟩ := ((eventually_ge_atTop (0:ℝ)).and
      (ht.eventually (gt_mem_nhds (by positivity : 0 < k/2*ε)))).exists
    refine ⟨a, fun b hab => ?_⟩
    have hp := hy.travel hk h ha hab (fun t ht => hb t (ha.trans ht.1))
    exact lt_of_mul_lt_mul_left (hp.trans_lt hε') (by positivity)
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
  have hd : dist z y ≤ R/2 := le_of_tendsto (hz.dist tendsto_const_nhds)
    (by filter_upwards [eventually_ge_atTop 0] with t ht; exact (hinner t ht).le)
  have hm : z ∈ Metric.ball y R := hd.trans_lt (half_lt_self hR)
  have hmin : energy r z = energy r y := sub_eq_zero.mp
    (tendsto_nhds_unique ((hE.continuousAt.tendsto.comp hz).sub tendsto_const_nhds) he)
  refine ⟨hb,z,hm,hz,hmin,?_⟩
  show ∀ᶠ u in 𝓝 z, energy r z ≤ energy r u
  filter_upwards [Metric.isOpen_ball.mem_nhds hm] with u hu
  exact hmin.le.trans (hy u hu).1

#print axioms SlopeBall.gap_tendsto
#print axioms SlopeBall.basin
end
end MAIS.Decay
