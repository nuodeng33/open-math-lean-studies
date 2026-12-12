import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace MF25.AStrictQuartic

theorem linear_chart (J A Z d Q : ℝ) (hj : J ≠ 0) (hd : d ≠ 0)
    (h₁ : J-Q = 0) (h₂ : Z*A + d*(Z-Q-J) = 0)
    (h₃ : d*(-9*Z + 15*Q/4 - 3*J/4) = 0) :
    Q = J ∧ Z = J/3 ∧ d = A/5 := by
  have hq := (sub_eq_zero.mp h₁).symm
  have hz : Z = J/3 := by
    have h := (mul_eq_zero.mp h₃).resolve_left hd
    rw [hq] at h
    linear_combination -h / 9
  rw [hq, hz] at h₂
  refine ⟨hq, hz, ?_⟩
  apply mul_left_cancel₀ hj
  linear_combination -3 * h₂ / 5

theorem quadratic_chart (J A S Z d Q B : ℝ) (hj : J ≠ 0) (hs : S ≠ 0) (hd : d ≠ 0)
    (h₁ : J-Q = 0)
    (h₂ : A*Z/S + B*(J-Q) + d*(-2*Q-Z/4) = 0)
    (h₃ : B*(J-Q-Z) + d*(11*Q/4 + J/4 + 5*Z/4) = 0)
    (h₄ : B+d = 0) :
    Q = J ∧ Z = -4*J/3 ∧ d = -4*A/(5*S) ∧ B = 4*A/(5*S) := by
  have hq := (sub_eq_zero.mp h₁).symm
  have hb := eq_neg_of_add_eq_zero_left h₄
  rw [hb, hq] at h₃
  have hz : Z = -4*J/3 := by
    apply mul_left_cancel₀ hd
    linear_combination 4 * h₃ / 9
  rw [hq, hz] at h₂
  have hdiv := div_eq_iff hs |>.mp (show A*(-4*J/3)/S = -(B*(J-J) +
      d*(-2*J - (-4*J/3)/4)) by linear_combination h₂)
  have hval : d = -4*A/(5*S) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num : (5 : ℝ) ≠ 0) hs)]
    apply mul_left_cancel₀ hj
    linear_combination -3 * hdiv
  exact ⟨hq, hz, hval, by rw [hb, hval, neg_mul, neg_div, neg_neg]⟩

theorem count : (23576 : ℕ) + 2*(2*3*9 + 2*12 + 9*2) = 23768 := by decide

#print axioms linear_chart
#print axioms quadratic_chart
#print axioms count

end MF25.AStrictQuartic
