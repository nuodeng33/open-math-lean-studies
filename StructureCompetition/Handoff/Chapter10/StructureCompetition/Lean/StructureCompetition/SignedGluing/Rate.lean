module

public import StructureCompetition.PencilSelection.RepresentativeLimit

/-!
# A single scale for the two comparison bounds

SIGNED-GLUING.md §§1–2. Use the larger of the absolute residue and
the testing tolerance, including the exceptional residue zero.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def rate (η e : ℝ) := e / √(max |η| e)

variable {η e : ℝ}

theorem rate_nonneg (η : ℝ) (he : 0 ≤ e) : 0 ≤ rate η e :=
  div_nonneg he (Real.sqrt_nonneg _)

theorem rate_pos (η : ℝ) (he : 0 < e) : 0 < rate η e :=
  div_pos he (Real.sqrt_pos.mpr (lt_max_of_lt_right he))

theorem rate_zero (η : ℝ) : rate η 0 = 0 := zero_div _

theorem exceptional_rate (he : 0 ≤ e) : rate 0 e = √e := by
  rw [rate,abs_zero,max_eq_right he,Real.div_sqrt]

theorem rate_le_sqrt (η : ℝ) (he : 0 ≤ e) : rate η e ≤ √e := by
  rcases he.eq_or_lt with rfl|h
  · simp [rate]
  exact (div_le_div_of_nonneg_left h.le (Real.sqrt_pos.mpr h)
    (Real.sqrt_le_sqrt (le_max_right |η| e))).trans_eq Real.div_sqrt

theorem rate_formula (hη : η ≠ 0) (he : 0 ≤ e) :
    rate η e = min (√e) (e / √|η|) := by
  rcases le_total |η| e with h|h
  · have h' : √e ≤ e / √|η| := by
      exact Real.div_sqrt.symm.trans_le
        (div_le_div_of_nonneg_left he (Real.sqrt_pos.mpr (abs_pos.mpr hη))
          (Real.sqrt_le_sqrt h))
    rw [min_eq_left h',rate,max_eq_right h,Real.div_sqrt]
  have h' := rate_le_sqrt η he
  rw [rate,max_eq_left h] at h' ⊢
  exact (min_eq_right h').symm

theorem rate_tendsto (η : ℝ) (he : 0 ≤ e) :
    Tendsto (rate η) (𝓝[>] e) (𝓝 (rate η e)) := by
  by_cases h : η = 0
  · subst η
    rw [exceptional_rate he]
    refine (Real.continuous_sqrt.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (exceptional_rate (he.trans (le_of_lt hx))).symm
  have ha : 0 < max |η| e := lt_max_of_lt_left (abs_pos.mpr h)
  have hc : ContinuousAt (rate η) e := by
    unfold rate
    exact continuousAt_id.div ((continuousAt_const.max continuousAt_id).sqrt)
      (Real.sqrt_pos.mpr ha).ne'
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

theorem rate_covers (η : ℝ) (he : 0 ≤ e) {K : ℝ} (hK : √(max |η| e) ≤ K) :
    e ≤ K * rate η e := by
  rcases he.eq_or_lt with rfl|h
  · rw [rate_zero,mul_zero]
  have ht : 0 < √(max |η| e) := Real.sqrt_pos.mpr (lt_max_of_lt_right h)
  exact (mul_div_cancel₀ e ht.ne').symm.trans_le
    (mul_le_mul_of_nonneg_right hK (rate_nonneg η he))

end
end StructureCompetition.SignedGluing
