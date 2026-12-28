module

public import StructureCompetition.CubicTransition.ProfilesGauge

/-!
# Critical edge costs and inversion of the two thresholds

The weak and strict tests are proved together, retaining the flat
region of zero edge cost. The linear low-gap formula is needed when
the negative drift makes the length constraint active.
-/

@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set MeasureTheory Spacing

variable {t α c x v : ℝ}

lemma cost_join (ht : 1 ≤ t) (hv : 0 ≤ v) (he : -α = v) :
    (max (v-t*α) 0 / (t+1)) ^ (t+1) = v * (-α) ^ t := by
  have ht1 : 0 < t+1 := by linarith
  have h : v-t*α = v*(t+1) := by nlinarith
  rw [h, max_eq_left (mul_nonneg hv ht1.le), mul_div_cancel_right₀ _ ht1.ne', he]
  rcases hv.eq_or_lt with h0|h0
  · rw [← h0, Real.zero_rpow ht1.ne', zero_mul]
  · rw [Real.rpow_add_one h0.ne', mul_comm]

lemma costBranch_cont (ht : 1 ≤ t) (α : ℝ) :
    ContinuousOn (costBranch t α) (Ici 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h1 : Continuous (fun v : Ici (0:ℝ) => (max (v.val-t*α) 0 / (t+1)) ^ (t+1)) :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ t+1)).comp
      (((continuous_subtypeVal.sub continuous_const).max continuous_const).div_const _)
  have h2 : Continuous (fun v : Ici (0:ℝ) => v.val * (-α)^t) :=
    continuous_subtypeVal.mul continuous_const
  exact Continuous.if_le h1 h2 (continuous_const (y := -α)) continuous_subtypeVal
    (fun w he => cost_join ht w.property he)

lemma criticalL_cont (ht : 1 ≤ t) (α : ℝ) :
    ContinuousOn (Function.uncurry (criticalL t α)) (Ici 0 ×ˢ Icc 0 1) := by
  have h1 := (costBranch_cont ht α).comp
    (continuousOn_fst (s := Ici (0:ℝ) ×ˢ Icc (0:ℝ) 1)) (fun _ h => h.1)
  have h2 : Continuous (fun u : ℝ × ℝ => criticalM t u.2 ^ (t+1)) :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ t+1)).comp
    ((continuous_criticalM ht).comp continuous_snd)
  exact h1.div h2.continuousOn (fun _ h => (Real.rpow_pos_of_pos (criticalM_pos ht h.2) _).ne')

lemma costBranch_low (hv : 0 ≤ v) (h : v < -α) (t : ℝ) :
    costBranch t α v < (-α) ^ (t+1) := by
  have ha := hv.trans_lt h
  rw [costBranch, ite_eq_right h.not_ge, Real.rpow_add_one ha.ne', mul_comm _ (-α)]
  exact mul_lt_mul_of_pos_right h (Real.rpow_pos_of_pos ha _)

lemma costBranch_high (ht : 1 ≤ t) (ha : 0 < -α) (h : -α ≤ v) :
    (-α) ^ (t+1) ≤ costBranch t α v := by
  have ht1 : 0 < t+1 := by linarith
  rw [costBranch, ite_eq_left h]
  refine Real.rpow_le_rpow ha.le ((le_div_iff₀ ht1).mpr ?_) ht1.le
  exact le_max_of_le_left (by nlinarith)

/-- Inverse tests at a positive gauge argument, including the seam. -/
theorem cost_gauge_iff (ht : 1 ≤ t) (α : ℝ) {w : ℝ} (hw : 0 < w) (hv : 0 ≤ v) :
    (costBranch t α v ≤ w ^ (t+1) ↔ v ≤ gaugeBranch t α w) ∧
    (costBranch t α v < w ^ (t+1) ↔ v < gaugeBranch t α w) := by
  have ht1 : 0 < t+1 := by linarith
  rcases le_or_gt (-α) w with hW|hW
  · rcases le_or_gt (-α) v with hV|hV
    · have hz : 0 ≤ max (v-t*α) 0 / (t+1) := div_nonneg (le_max_right _ _) ht1.le
      have hwp := mul_pos hw ht1
      rw [costBranch, gaugeBranch, ite_eq_left hV, ite_eq_left hW,
        Real.rpow_le_rpow_iff hz hw.le ht1, Real.rpow_lt_rpow_iff hz hw.le ht1,
        div_le_iff₀ ht1, div_lt_iff₀ ht1, max_le_iff, max_lt_iff,
        and_iff_left hwp.le, and_iff_left hwp]
      constructor <;> constructor <;> intro h <;> linarith
    · have h₁ := (costBranch_low hv hV t).trans_le
        (Real.rpow_le_rpow (hv.trans hV.le) hW ht1.le)
      have h₂ := hV.trans_le (gaugeBranch_high ht hW)
      exact ⟨iff_of_true h₁.le h₂.le, iff_of_true h₁ h₂⟩
  · have ha := hw.trans hW
    rcases le_or_gt (-α) v with hV|hV
    · have h₁ := (Real.rpow_lt_rpow hw.le hW ht1).trans_le (costBranch_high ht ha hV)
      have h₂ := (gaugeBranch_low ht hw.le hW).trans_le hV
      exact ⟨iff_of_false h₁.not_ge h₂.not_ge, iff_of_false h₁.not_gt h₂.not_gt⟩
    · rw [costBranch, gaugeBranch, ite_eq_right hV.not_ge, ite_eq_right hW.not_ge,
        le_div_iff₀ (Real.rpow_pos_of_pos ha _), lt_div_iff₀ (Real.rpow_pos_of_pos ha _)]
      exact ⟨Iff.rfl, Iff.rfl⟩

theorem critical_thresholds (ht : 1 ≤ t) (α : ℝ) (hc : 0 < c)
    (hx : x ∈ Icc (0:ℝ) 1) (hv : 0 ≤ v) :
    (criticalL t α v x ≤ c ↔ v ≤ criticalG t α c x) ∧
    (criticalL t α v x < c ↔ v < criticalG t α c x) := by
  have hM := Real.rpow_pos_of_pos (criticalM_pos ht hx) (t+1)
  rw [criticalL, div_le_iff₀ hM, div_lt_iff₀ hM, ← criticalA_pow ht hc.le hx]
  exact cost_gauge_iff ht α (criticalA_pos ht hc hx) hv

end StructureCompetition.CubicTransition
