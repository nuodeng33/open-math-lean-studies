import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Field.Power
import Mathlib.Tactic.NormNum

namespace MF25.ABalancedZeroIndex

def P (x : ℝ) :=
  495616*x^6 + 571904*x^5 + 223488*x^4 + 28352*x^3 - 1264*x^2 - 278*x + 9

theorem two_intervals :
    (∃ x ∈ Set.Ioo (0 : ℝ) (1/20), P x = 0) ∧
    (∃ x ∈ Set.Ioo (1/20 : ℝ) (1/10), P x = 0) := by
  have hc : Continuous P := by unfold P; fun_prop
  have ha : 0 < P 0 := by norm_num [P]
  have hb : P (1/20) < 0 := by norm_num [P]
  have hd : 0 < P (1/10) := by norm_num [P]
  exact ⟨intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1/20) hc.continuousOn ⟨hb, ha⟩,
    intermediate_value_Ioo (by norm_num : (1/20 : ℝ) ≤ 1/10) hc.continuousOn ⟨hb, hd⟩⟩

theorem opposite_signs {t J : ℝ} (ht : t ≠ 0) (hj : J ≠ 0) :
    (t^(-33 : ℤ)*J) * ((-t)^(-33 : ℤ)*J) < 0 := by
  have h : Odd (-33 : ℤ) := ⟨-17, by norm_num⟩
  rw [h.neg_zpow, neg_mul, mul_neg, ← pow_two]
  exact neg_neg_of_pos (sq_pos_of_ne_zero (mul_ne_zero (zpow_ne_zero _ ht) hj))

theorem counts : (6 : ℕ)+9+9+9+15+15+15 = 78 ∧ (78 : ℤ)-1-18-27+1 = 33 ∧
    (12*6+6 : ℕ)/2 = 39 ∧ (39 : ℕ)*6 = 234 := by
  norm_num

#print axioms two_intervals
#print axioms opposite_signs
#print axioms counts

end MF25.ABalancedZeroIndex
