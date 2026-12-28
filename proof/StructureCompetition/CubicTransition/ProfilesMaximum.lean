module

public import StructureCompetition.CubicTransition.ProfilesConstants

/-!
# The length-constrained maximum in equation (4)

A tangent bound from Bernoulli's inequality handles real powers,
including t=1. When v < -α the unconstrained maximizer is beyond v,
and the upper endpoint is optimal.
-/

@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set MeasureTheory Spacing

variable {t α c x v : ℝ}

noncomputable def criticalObjective (t α v s : ℝ) : ℝ :=
  s * (max (v-s-t*α) 0 / t) ^ t

noncomputable def criticalMaximizer (t α v : ℝ) : ℝ :=
  if -α ≤ v then max (v-t*α) 0 / (t+1) else v

/-- Bernoulli in tangent form, with a denominator cleared. -/
theorem power_tangent (ht : 1 ≤ t) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (b + t*(a-b)) * b ^ t ≤ b * a ^ t := by
  have hh : -1 ≤ a/b - 1 := by linarith [div_nonneg ha hb.le]
  have h := one_add_mul_self_le_rpow_one_add hh ht
  rw [show 1 + (a/b-1) = a/b by ring, Real.div_rpow ha hb.le,
    le_div_iff₀ (Real.rpow_pos_of_pos hb _)] at h
  have he : b*(1+t*(a/b-1)) = b+t*(a-b) := by field_simp
  rw [← he, mul_assoc]
  exact mul_le_mul_of_nonneg_left h hb.le

lemma objective_unconstrained_le (ht : 1 ≤ t) (α v s : ℝ) :
    criticalObjective t α v s ≤ (max (v-t*α) 0 / (t+1)) ^ (t+1) := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t+1 := by linarith
  let w := max (v-t*α) 0 / (t+1)
  have hw : 0 ≤ w := div_nonneg (le_max_right _ _) ht1.le
  by_cases h : 0 < v-s-t*α
  · let y := (v-s-t*α)/t
    have hy : 0 < y := div_pos h ht0
    have hy' : y*t = v-s-t*α := div_mul_cancel₀ _ ht0.ne'
    have hw' : w*(t+1) = max (v-t*α) 0 := div_mul_cancel₀ _ ht1.ne'
    have hle : s ≤ y+(t+1)*(w-y) := by linarith [le_max_left (v-t*α) 0]
    have htan := power_tangent (by linarith : 1 ≤ t+1) hw hy
    rw [criticalObjective, max_eq_left h.le]
    change s*y^t ≤ w ^ (t+1)
    apply (mul_le_mul_iff_of_pos_right hy).mp
    rw [mul_assoc, ← Real.rpow_add_one hy.ne', mul_comm (w ^ (t+1))]
    exact (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hy.le _)).trans htan
  · rw [criticalObjective, max_eq_right (not_lt.mp h), zero_div, Real.zero_rpow ht0.ne', mul_zero]
    exact Real.rpow_nonneg hw _

lemma objective_low_le (ht : 1 ≤ t) {s : ℝ} (hs : s ∈ Icc (0:ℝ) v) (h : v < -α) :
    criticalObjective t α v s ≤ v * (-α) ^ t := by
  have ht0 : 0 < t := by linarith
  have hv := hs.1.trans hs.2
  have ha := hv.trans_lt h
  have hpos : 0 < v-s-t*α := by nlinarith [hs.2]
  let y := (v-s-t*α)/t
  have hy : 0 < y := div_pos hpos ht0
  have hy' : y*t = v-s-t*α := div_mul_cancel₀ _ ht0.ne'
  have hle : -α ≤ y := (le_div_iff₀ ht0).mpr (by linarith [hs.2])
  have haux : y+t*(-α-y) = y-v+s := by linarith
  have htan := power_tangent ht ha.le hy
  rw [haux] at htan
  have hcomp : s*y ≤ v*(y-v+s) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr (h.le.trans hle))]
  rw [criticalObjective, max_eq_left hpos.le]
  change s*y^t ≤ v*(-α)^t
  apply (mul_le_mul_iff_of_pos_right hy).mp
  calc
    _ = s*y*y^t := by ring
    _ ≤ v*(y-v+s)*y^t := mul_le_mul_of_nonneg_right hcomp (Real.rpow_nonneg hy.le _)
    _ ≤ v*(y*(-α)^t) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left htan hv
    _ = _ := by ring

theorem critical_maximizer (ht : 1 ≤ t) (α : ℝ) (hv : 0 ≤ v) :
    criticalMaximizer t α v ∈ Icc (0:ℝ) v ∧
      criticalObjective t α v (criticalMaximizer t α v) = costBranch t α v := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t+1 := by linarith
  unfold criticalMaximizer costBranch
  split
  · rename_i h
    let w := max (v-t*α) 0 / (t+1)
    have hw : 0 ≤ w := div_nonneg (le_max_right _ _) ht1.le
    have hle : w ≤ v := by
      apply (div_le_iff₀ ht1).mpr
      apply max_le _ (mul_nonneg hv ht1.le)
      nlinarith [mul_nonneg ht0.le (show 0 ≤ v+α by linarith)]
    refine ⟨⟨hw, hle⟩, ?_⟩
    change criticalObjective t α v w = w ^ (t+1)
    rcases hw.eq_or_lt with h0|h0
    · rw [← h0, criticalObjective, zero_mul, Real.zero_rpow ht1.ne']
    have hpos : 0 < v-t*α := by
      by_contra! hn
      have he : w = 0 := by unfold w; rw [max_eq_right hn, zero_div]
      exact h0.ne' he
    have hw' : w*(t+1) = v-t*α := by
      unfold w
      rw [div_mul_cancel₀ _ ht1.ne', max_eq_left hpos.le]
    have he : v-w-t*α = w*t := by linarith
    rw [criticalObjective, he, max_eq_left (mul_pos h0 ht0).le, mul_div_cancel_right₀ _ ht0.ne',
      Real.rpow_add_one h0.ne', mul_comm]
  · rename_i h
    have ha : 0 < -α := hv.trans_lt (not_le.mp h)
    refine ⟨⟨hv, le_rfl⟩, ?_⟩
    rw [criticalObjective, show v-v-t*α = -α*t by ring, max_eq_left (mul_pos ha ht0).le,
      mul_div_cancel_right₀ _ ht0.ne']

theorem criticalL_isGreatest (ht : 1 ≤ t) (α : ℝ) (hv : 0 ≤ v) (hx : x ∈ Icc (0:ℝ) 1) :
    IsGreatest ((fun s => criticalObjective t α v s / criticalM t x ^ (t+1)) '' Icc 0 v)
      (criticalL t α v x) := by
  obtain ⟨hm, he⟩ := critical_maximizer ht α hv
  refine ⟨⟨_, hm, by dsimp only; rw [he]; rfl⟩, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (criticalM_pos ht hx).le _)
  unfold costBranch
  split
  · exact objective_unconstrained_le ht _ _ _
  · rename_i h
    exact objective_low_le ht hs (not_le.mp h)

/-- A strict sublevel of the optimum can be witnessed with unused
length. This also covers the constrained regime where the maximum
itself is only attained at the right endpoint. -/
theorem criticalL_slack (ht : 1 ≤ t) (α : ℝ) (hv : 0 ≤ v) (hx : x ∈ Icc (0:ℝ) 1)
    (hc : 0 < c) (h : c < criticalL t α v x) :
    ∃ s ∈ Ioo (0:ℝ) v, c < criticalObjective t α v s / criticalM t x ^ (t+1) := by
  obtain ⟨s, hs, he⟩ := (criticalL_isGreatest ht α hv hx).1
  let f := fun u => criticalObjective t α v u / criticalM t x ^ (t+1)
  have hfs : c < f s := h.trans_eq he.symm
  have hs0 : 0 < s := by
    rcases hs.1.eq_or_lt with heq|hlt
    · have hh : f s = 0 := by rw [← heq]; simp [f, criticalObjective]
      exact (hc.not_ge (hfs.trans_eq hh).le).elim
    · exact hlt
  have hf : Continuous f := by
    unfold f criticalObjective
    refine (continuous_id.mul ((Real.continuous_rpow_const (by linarith : 0 ≤ t)).comp ?_)).div_const _
    exact (((continuous_const.sub continuous_id).sub continuous_const).max continuous_const).div_const _
  obtain ⟨a, b, ⟨ha, hb⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hf.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hfs))
  obtain ⟨u, hu, hu'⟩ := exists_between (max_lt hs0 ha)
  exact ⟨u, ⟨(max_lt_iff.mp hu).1, hu'.trans_le hs.2⟩,
    hsub ⟨(max_lt_iff.mp hu).2, hu'.trans hb⟩⟩

end StructureCompetition.CubicTransition
