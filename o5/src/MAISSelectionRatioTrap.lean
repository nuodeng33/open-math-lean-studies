module

public import MAISSelectionSlowTime

@[expose] public section

/-!
# Finite-time trapping of the resonant radial ratio

Use the compact-interval Lipschitz FTC to turn an almost-everywhere
derivative bound above a threshold into a finite trapping time.
-/

open Filter MeasureTheory Set
open scoped Interval NNReal Topology

namespace MAIS.SelectionRatioTrap

private theorem exists_last_time_le {u : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn u (Icc a b)) (ha : u a ≤ K) (hb : K < u b) :
    ∃ r ∈ Ico a b, u r ≤ K ∧ ∀ t ∈ Ioc r b, K < u t := by
  let S := Icc a b ∩ u ⁻¹' Iic K
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨r, hr⟩ := hS.exists_isGreatest ⟨a, left_mem_Icc.mpr hab, ha⟩
  have hrmem := hr.1
  have hrlt : r < b := lt_of_le_of_ne hrmem.1.2 fun h => (not_le_of_gt hb) (h ▸ hrmem.2)
  refine ⟨r, ⟨hrmem.1.1, hrlt⟩, hrmem.2, ?_⟩
  intro t ht
  exact lt_of_not_ge fun h => (not_le_of_gt ht.1) (hr.2 ⟨⟨hrmem.1.1.trans ht.1.le, ht.2⟩, h⟩)

private theorem exists_lipschitzOnWith_to_right {u : ℝ → ℝ} {T a b : ℝ}
    (hloc : LocallyLipschitzOn (Ici T) u) (ha : T ≤ a) (hab : a < b) :
    ∃ t ∈ Ioc a b, ∃ L : ℝ≥0, LipschitzOnWith L u (Icc a t) := by
  obtain ⟨L, V, hV, hLip⟩ := hloc ha
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hV
  let t := min b (a + r / 2)
  refine ⟨t, ⟨lt_min hab (by linarith), min_le_left _ _⟩, L, hLip.mono ?_⟩
  intro x hx
  apply hsub
  refine ⟨Metric.mem_ball.mpr ?_, ha.trans hx.1⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
  linarith [hx.2.trans (min_le_right b (a + r / 2))]

private theorem sub_le_of_lipschitzOn_of_stays_above {u u' : ℝ → ℝ} {a b K c : ℝ} {L : ℝ≥0}
    (hab : a ≤ b) (hc : 0 < c) (hlip : LipschitzOnWith L u (Icc a b))
    (hAbove : ∀ t ∈ Ioo a b, K ≤ u t)
    (hder : ∀ᵐ t : ℝ, t ∈ Ioo a b → HasDerivAt u (u' t) t ∧ (K ≤ u t → u' t ≤ -c * u t)) :
    u b - u a ≤ -(c * K) * (b - a) := by
  obtain ⟨hint, heq⟩ := SelectionSlowTime.integral_eq_sub_of_lipschitzOn hab hlip
    (hder.mono fun _ h ht => (h ht).1)
  have hBound : u' ≤ᵐ[volume.restrict (Icc a b)] (fun _ => -(c * K)) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_of_ae hder, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    have htAbove := hAbove t hmem
    exact ((ht hmem).2 htAbove).trans (by
      simpa only [neg_mul] using mul_le_mul_of_nonpos_left htAbove (neg_nonpos.mpr hc.le))
  have h := intervalIntegral.integral_mono_ae_restrict hab hint intervalIntegrable_const hBound
  simpa only [heq, intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h

/-- If the path stays above the threshold throughout an interval, its decrease
is at least `c * K` times the interval length. -/
theorem sub_le_of_stays_above {u u' : ℝ → ℝ} {T a b K c : ℝ}
    (ha : T ≤ a) (hab : a ≤ b) (hc : 0 < c) (hloc : LocallyLipschitzOn (Ici T) u)
    (hAbove : ∀ t ∈ Ioo a b, K ≤ u t)
    (hder : ∀ᵐ t : ℝ, T < t → HasDerivAt u (u' t) t ∧ (K ≤ u t → u' t ≤ -c * u t)) :
    u b - u a ≤ -(c * K) * (b - a) := by
  let w (t : ℝ) := u t + c * K * t
  have hsubset : Icc a b ⊆ Ici T := fun t ht => ha.trans ht.1
  have hcont : ContinuousOn w (Icc a b) :=
    (hloc.continuousOn.mono hsubset).add (by fun_prop)
  by_contra! hbad
  have hwb : w a < w b := by dsimp [w]; nlinarith only [hbad]
  obtain ⟨r, hr, hwr, hlast⟩ := exists_last_time_le hab hcont le_rfl hwb
  obtain ⟨t, ht, L, hLip⟩ := exists_lipschitzOnWith_to_right hloc (ha.trans hr.1) hr.2
  have hsub (x : ℝ) (hx : x ∈ Ioo r t) : x ∈ Ioo a b :=
    ⟨hr.1.trans_lt hx.1, hx.2.trans_le ht.2⟩
  have hdrop := sub_le_of_lipschitzOn_of_stays_above ht.1.le hc hLip
    (fun x hx => hAbove x (hsub x hx)) (hder.mono fun _ h hx => h (ha.trans_lt (hsub _ hx).1))
  have hwt := hlast t ht
  dsimp [w] at hwr hwt
  nlinarith only [hwr, hwt, hdrop]

/-- The sublevel set is forward invariant even if the derivative inequality
is imposed only almost everywhere. -/
theorem le_of_started_le {u u' : ℝ → ℝ} {T a b K c : ℝ}
    (ha : T ≤ a) (hab : a ≤ b) (hc : 0 < c) (hK : 0 < K)
    (hloc : LocallyLipschitzOn (Ici T) u) (hstart : u a ≤ K)
    (hder : ∀ᵐ t : ℝ, T < t → HasDerivAt u (u' t) t ∧ (K ≤ u t → u' t ≤ -c * u t)) :
    u b ≤ K := by
  by_contra! hbad
  obtain ⟨r, hr, hur, hlast⟩ := exists_last_time_le hab
    (hloc.continuousOn.mono fun _ ht => ha.trans ht.1) hstart hbad
  have hdrop := sub_le_of_stays_above (ha.trans hr.1) hr.2.le hc hloc
    (fun t ht => (hlast t ⟨ht.1, ht.2.le⟩).le) hder
  have hneg := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_pos hc hK).le)
    (sub_nonneg.mpr hr.2.le)
  linarith only [hur, hbad, hdrop, hneg]

/-- A positive barrier is reached within an explicit finite time. -/
theorem le_after_trapping_time {u u' : ℝ → ℝ} {T K c b : ℝ}
    (hc : 0 < c) (hK : 0 < K) (hloc : LocallyLipschitzOn (Ici T) u)
    (hder : ∀ᵐ t : ℝ, T < t → HasDerivAt u (u' t) t ∧ (K ≤ u t → u' t ≤ -c * u t))
    (hb : T + max 0 ((u T - K) / (c * K)) ≤ b) : u b ≤ K := by
  have hTb : T ≤ b := (le_add_of_nonneg_right (le_max_left 0 _)).trans hb
  by_cases hex : ∃ a ∈ Icc T b, u a ≤ K
  · obtain ⟨a, ha, hua⟩ := hex
    exact le_of_started_le ha.1 ha.2 hc hK hloc hua hder
  · have hAbove (t : ℝ) (ht : t ∈ Icc T b) : K < u t :=
      lt_of_not_ge fun h => hex ⟨t, ht, h⟩
    have hdrop := sub_le_of_stays_above le_rfl hTb hc hloc
      (fun t ht => (hAbove t (Ioo_subset_Icc_self ht)).le) hder
    have hdiv : (u T - K) / (c * K) ≤ b - T := by linarith only [hb, le_max_right 0 ((u T - K) / (c * K))]
    have hmul := (div_le_iff₀ (mul_pos hc hK)).mp hdiv
    nlinarith only [hdrop, hmul]

noncomputable def ratioVelocity (δ s δ' s' : ℝ → ℝ) (t : ℝ) : ℝ :=
  δ' t / s t - (δ t / s t) * (s' t / s t)

theorem hasDerivAt_ratio {δ s δ' s' : ℝ → ℝ} {t : ℝ} (hs : s t ≠ 0)
    (hδ : HasDerivAt δ (δ' t) t) (hsD : HasDerivAt s (s' t) t) :
    HasDerivAt (fun x => δ x / s x) (ratioVelocity δ s δ' s' t) t := by
  convert hδ.div hsD hs using 1
  unfold ratioVelocity
  field_simp

/-- A small logarithmic derivative of the denominator preserves the strict
decay inequality for the ratio on the nonnegative region. -/
theorem ratioVelocity_le {δ s δ' s' : ℝ → ℝ} {c t : ℝ} (hs : 0 < s t)
    (hu : 0 ≤ δ t / s t) (hδ : δ' t ≤ -c * δ t) (hlog : -(c / 2) ≤ s' t / s t) :
    ratioVelocity δ s δ' s' t ≤ -(c / 2) * (δ t / s t) := by
  unfold ratioVelocity
  calc
    _ ≤ (-c * δ t) / s t - (δ t / s t) * (-(c / 2)) :=
      sub_le_sub (div_le_div_of_nonneg_right hδ hs.le) (mul_le_mul_of_nonneg_left hlog hu)
    _ = _ := by ring

/-- The denominator's logarithmic derivative only needs a lower bound at
late times when the ratio is at or above the barrier. -/
theorem ratio_eventually_trapped_of_logDeriv_lower {δ s δ' s' : ℝ → ℝ} {T c K : ℝ}
    (hc : 0 < c) (hK : 0 < K)
    (hs : ∀ t, T ≤ t → 0 < s t) (hloc : LocallyLipschitzOn (Ici T) (fun t => δ t / s t))
    (hlog : ∀ᶠ t in atTop, K ≤ δ t / s t → -(c / 2) ≤ s' t / s t)
    (hder : ∀ᵐ t : ℝ, T < t → HasDerivAt δ (δ' t) t ∧ HasDerivAt s (s' t) t ∧
      (K ≤ δ t / s t → δ' t ≤ -c * δ t)) :
    ∀ᶠ t in atTop, δ t / s t ≤ K := by
  obtain ⟨U, hU⟩ := eventually_atTop.mp hlog
  let a := max T U
  have haT : T ≤ a := le_max_left _ _
  have haU : U ≤ a := le_max_right _ _
  have hder' : ∀ᵐ t : ℝ, a < t → HasDerivAt (fun x => δ x / s x) (ratioVelocity δ s δ' s' t) t ∧
      (K ≤ δ t / s t → ratioVelocity δ s δ' s' t ≤ -(c / 2) * (δ t / s t)) := by
    filter_upwards [hder] with t ht
    intro hat
    have hst := hs t (haT.trans hat.le)
    obtain ⟨hd, hsD, hdec⟩ := ht (haT.trans_lt hat)
    refine ⟨hasDerivAt_ratio hst.ne' hd hsD, fun hu => ?_⟩
    exact ratioVelocity_le hst (hK.le.trans hu) (hdec hu) (hU t (haU.trans hat.le) hu)
  have hLocA : LocallyLipschitzOn (Ici a) (fun t => δ t / s t) :=
    hloc.mono fun _ ht => haT.trans ht
  have hhalf : 0 < c / 2 := by positivity
  refine eventually_atTop.mpr ⟨a + max 0 ((δ a / s a - K) / ((c / 2) * K)), ?_⟩
  intro b hb
  exact le_after_trapping_time (u := fun t => δ t / s t) (T := a) (b := b) hhalf hK hLocA hder' hb

/-- If `δ'` has relative decay in the superlevel region and the logarithmic
derivative of `s` tends to zero, then `δ / s` is eventually trapped. -/
theorem ratio_eventually_trapped {δ s δ' s' : ℝ → ℝ} {T c K : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hs : ∀ t, T ≤ t → 0 < s t) (hloc : LocallyLipschitzOn (Ici T) (fun t => δ t / s t))
    (hlog : Tendsto (fun t => s' t / s t) atTop (𝓝 0))
    (hder : ∀ᵐ t : ℝ, T < t → HasDerivAt δ (δ' t) t ∧ HasDerivAt s (s' t) t ∧
      (K ≤ δ t / s t → δ' t ≤ -c * δ t)) :
    ∀ᶠ t in atTop, δ t / s t ≤ K :=
  ratio_eventually_trapped_of_logDeriv_lower hc hK hs hloc
    ((hlog.eventually_const_lt (show -(c / 2) < 0 by linarith)).mono fun _ h _ => h.le) hder

#print axioms sub_le_of_stays_above
#print axioms le_of_started_le
#print axioms le_after_trapping_time
#print axioms hasDerivAt_ratio
#print axioms ratioVelocity_le
#print axioms ratio_eventually_trapped_of_logDeriv_lower
#print axioms ratio_eventually_trapped

end MAIS.SelectionRatioTrap
