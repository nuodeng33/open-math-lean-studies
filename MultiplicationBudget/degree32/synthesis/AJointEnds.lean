import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MF25.AJointEnds

def H (y : ℝ) := -15*y^2 + 21*y - 1

/-- At a root, 15*(y-1/15)*(y-1) = 5*y. The smaller root thus satisfies
a sharper upper bound than the endpoint used in the sign test. -/
theorem locate {y : ℝ} (hy : H y = 0) :
    (0 < y ∧ y < 1/15) ∨ (1 < y ∧ y < 2) := by
  unfold H at hy
  have hp : 0 < y := by linarith [sq_nonneg y]
  have hu : y < 2 := by linarith [sq_nonneg (y-1)]
  by_cases hs : y < 1/15
  · exact Or.inl ⟨hp, hs⟩
  · refine Or.inr ⟨?_, hu⟩
    by_contra! hl
    have hn := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hs)) (sub_nonneg.mpr hl)
    linarith

theorem interval_signs {y : ℝ} (hy : H y = 0) :
    (0 < y ∧ y < 1/10 → 0 < 5*y^2 - 15*y + 1 ∧ 0 < y^2 - 20*y + 7) ∧
    (1 < y ∧ y < 2 → 5*y^2 - 15*y + 1 < 0 ∧ y^2 - 20*y + 7 < 0) := by
  have hl := locate hy
  unfold H at hy
  constructor
  · rintro ⟨_, hu⟩
    rcases hl with ⟨_, hs⟩ | ⟨hs, _⟩
    · constructor <;> linarith
    · linarith
  · rintro ⟨hp, _⟩
    constructor <;> linarith

theorem root_signs {y : ℝ} (hy : H y = 0) :
    0 < y ∧ 0 < (5*y^2 - 15*y + 1)*(y^2 - 20*y + 7) := by
  rcases locate hy with ⟨hp, hu⟩ | ⟨hp, hu⟩
  · obtain ⟨hf, hg⟩ := (interval_signs hy).1 ⟨hp, by linarith⟩
    exact ⟨hp, mul_pos hf hg⟩
  · obtain ⟨hf, hg⟩ := (interval_signs hy).2 ⟨hp, hu⟩
    exact ⟨by linarith, mul_pos_of_neg_of_neg hf hg⟩

theorem two_intervals :
    (∃ y ∈ Set.Ioo (0 : ℝ) (1/10), H y = 0) ∧ (∃ y ∈ Set.Ioo (1 : ℝ) 2, H y = 0) := by
  have hc : Continuous H := by unfold H; fun_prop
  exact ⟨intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1/10) hc.continuousOn
    ⟨by norm_num [H], by norm_num [H]⟩,
    intermediate_value_Ioo' (by norm_num : (1 : ℝ) ≤ 2) hc.continuousOn
    ⟨by norm_num [H], by norm_num [H]⟩⟩

theorem count : (18766 : ℕ) + 2*2*18 = 18838 := by norm_num

#print axioms locate
#print axioms interval_signs
#print axioms root_signs
#print axioms two_intervals
#print axioms count

end MF25.AJointEnds
