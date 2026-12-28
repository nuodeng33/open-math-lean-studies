module

public import StructureCompetition.CubicTransition.ProfilesBase

/-!
# Continuity and strict growth of the piecewise gauge

The negative drift branch starts at zero, then joins the linear
branch at -α. All claims at the junction include equality.
-/

@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set MeasureTheory Spacing

variable {t α c x v : ℝ}

lemma gauge_join (ht : 1 ≤ t) {w : ℝ} (hw : 0 ≤ w) (he : -α = w) :
    (t+1)*w + t*α = w ^ (t+1) / (-α) ^ t := by
  have ht0 : 0 < t := by linarith
  rw [he]
  rcases hw.eq_or_lt with h|h
  · have hα : α = 0 := by linarith
    rw [← h, hα, Real.zero_rpow (by linarith : t+1 ≠ 0)]
    simp
  · rw [Real.rpow_add_one h.ne', mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos h _).ne']
    nlinarith

lemma gaugeBranch_cont (ht : 1 ≤ t) (α : ℝ) :
    ContinuousOn (gaugeBranch t α) (Ici 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h1 : Continuous (fun w : Ici (0:ℝ) => (t+1)*w.val + t*α) := by fun_prop
  have h2 : Continuous (fun w : Ici (0:ℝ) => w.val ^ (t+1) / (-α) ^ t) :=
    ((Real.continuous_rpow_const (by linarith : 0 ≤ t+1)).comp continuous_subtypeVal).div_const _
  exact Continuous.if_le h1 h2 (continuous_const (y := -α)) continuous_subtypeVal
    (fun w he => gauge_join ht w.property he)

lemma gaugeBranch_low (ht : 1 ≤ t) {w : ℝ} (hw : 0 ≤ w) (h : w < -α) :
    gaugeBranch t α w < -α := by
  have ha := hw.trans_lt h
  rw [gaugeBranch, ite_eq_right h.not_ge, div_lt_iff₀ (Real.rpow_pos_of_pos ha _)]
  exact (Real.rpow_lt_rpow hw h (by linarith : 0 < t+1)).trans_eq
    ((Real.rpow_add_one ha.ne' _).trans (mul_comm _ _))

lemma gaugeBranch_high (ht : 1 ≤ t) {w : ℝ} (h : -α ≤ w) :
    -α ≤ gaugeBranch t α w := by
  rw [gaugeBranch, ite_eq_left h]
  nlinarith [mul_nonneg (by linarith : 0 ≤ t+1) (show 0 ≤ w+α by linarith)]

theorem gaugeBranch_strict (ht : 1 ≤ t) (α : ℝ) :
    StrictMonoOn (gaugeBranch t α) (Ici 0) := by
  intro u hu w hw h
  change 0 ≤ u at hu
  change 0 ≤ w at hw
  by_cases hlo : -α ≤ u
  · rw [gaugeBranch, gaugeBranch, ite_eq_left hlo, ite_eq_left (hlo.trans h.le)]
    exact add_lt_add_left (mul_lt_mul_of_pos_left h (by linarith)) _
  by_cases hhi : -α ≤ w
  · exact (gaugeBranch_low ht hu (not_le.mp hlo)).trans_le (gaugeBranch_high ht hhi)
  have ha : 0 < -α := hw.trans_lt (not_le.mp hhi)
  rw [gaugeBranch, gaugeBranch, ite_eq_right hlo, ite_eq_right hhi]
  exact (div_lt_div_iff_of_pos_right (Real.rpow_pos_of_pos ha _)).mpr
    (Real.rpow_lt_rpow hu h (by linarith))

lemma gaugeBranch_zero (ht : 1 ≤ t) (α : ℝ) :
    gaugeBranch t α 0 = max (t*α) 0 := by
  unfold gaugeBranch
  have ht0 : 0 < t := by linarith
  split
  · rename_i h
    have hp : 0 ≤ α := by linarith
    simp [max_eq_left (mul_nonneg ht0.le hp)]
  · rename_i h
    have hp : α ≤ 0 := by linarith
    rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos ht0.le hp),
      Real.zero_rpow (by linarith : t+1 ≠ 0), zero_div]

lemma gaugeBranch_pos (ht : 1 ≤ t) (α : ℝ) {w : ℝ} (hw : 0 < w) :
    0 < gaugeBranch t α w := by
  have h := gaugeBranch_strict ht α (show (0:ℝ) ∈ Ici (0:ℝ) from le_rfl) hw.le hw
  rw [gaugeBranch_zero ht] at h
  exact (le_max_right _ _).trans_lt h

lemma criticalG_pos (ht : 1 ≤ t) (α : ℝ) (hc : 0 < c) (hx : x ∈ Icc (0:ℝ) 1) :
    0 < criticalG t α c x :=
  gaugeBranch_pos ht α (criticalA_pos ht hc hx)

lemma criticalG_cont (ht : 1 ≤ t) (α : ℝ) :
    ContinuousOn (Function.uncurry (criticalG t α)) (Ioi 0 ×ˢ Icc 0 1) :=
  (gaugeBranch_cont ht α).comp (continuous_criticalA ht).continuousOn
    (fun _ h => (criticalA_pos ht h.1 h.2).le)

lemma criticalG_strict (ht : 1 ≤ t) (α : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    StrictMonoOn (fun c => criticalG t α c x) (Ioi 0) := by
  intro c hc d hd hcd
  exact gaugeBranch_strict ht α (criticalA_pos ht hc hx).le (criticalA_pos ht hd hx).le
    (criticalA_strict ht hx (le_of_lt hc) (le_of_lt hd) hcd)

lemma criticalG_positive (ht : 1 ≤ t) (α : ℝ) (hc : 0 < c) :
    Positive (criticalG t α c) :=
  ⟨fun _ hx => criticalG_pos ht α hc hx,
    (criticalG_cont ht α).comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hx => ⟨hc, hx⟩)⟩

lemma criticalG_endpoints (ht : 1 ≤ t) (α c : ℝ) :
    criticalG t α c 0 = gaugeBranch t α (c ^ (1/(t+1))) ∧
    criticalG t α c 1 = gaugeBranch t α (c ^ (1/(t+1))) := by
  obtain ⟨hl, hr⟩ := criticalM_endpoints ht
  simp [criticalG, criticalA, hl, hr]

theorem criticalG_bounds (ht : 1 ≤ t) (α : ℝ) (hc : 0 < c) (hx : x ∈ Icc (0:ℝ) 1) :
    gaugeBranch t α (c ^ (1/(t+1))) ≤ criticalG t α c x ∧
    criticalG t α c x ≤ gaugeBranch t α (c ^ (1/(t+1))*2) := by
  have hu := (Real.rpow_pos_of_pos hc (1/(t+1))).le
  have hv := (criticalA_pos ht hc hx).le
  obtain ⟨hl, hh⟩ := criticalA_bounds ht hc.le hx
  exact ⟨(gaugeBranch_strict ht α).monotoneOn hu hv hl,
    (gaugeBranch_strict ht α).monotoneOn hv (hv.trans hh) hh⟩

end StructureCompetition.CubicTransition
