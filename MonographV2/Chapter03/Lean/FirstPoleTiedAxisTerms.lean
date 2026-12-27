import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace MultiplicationBudget.BReflection.Balanced.Blowup.Endpoint

variable {K : Type*} [Field K] [CharP K 31]

/-- Eliminate h and factor the remaining quadratic over the prime field. -/
theorem endpoint_split {h d : K}
    (e₁ : 12 + 25*h + 14*d + 22*h*d + 4*d^2 = 0)
    (e₂ : 24 + 20*h + 27*d = 0) :
    h = 5 - 6*d ∧ (d = 5 ∨ d = 4) := by
  have hp : (31 : K) = 0 := by simpa using CharP.cast_eq_zero K 31
  have hh : h = 5 - 6*d := by
    linear_combination 14*e₂ - (11 + 9*h + 12*d)*hp
  have hd : (d-5)*(d-4) = 0 := by
    linear_combination -8*(e₁ - (25 + 22*d)*hh) - (33*d^2 + 7*d - 36)*hp
  exact ⟨hh, (mul_eq_zero.mp hd).imp sub_eq_zero.mp sub_eq_zero.mp⟩

theorem exclude_five {f g c : K}
    (e₁ : 29*f + 23*c + 12 = 0) (e₂ : 29*g + 23*c + 1 = 0)
    (e₃ : 16*f + 16*g + 9*c + 22 = 0) (e₄ : f + 19*g = 0) : False := by
  have hp : (31 : K) = 0 := by simpa using CharP.cast_eq_zero K 31
  apply one_ne_zero (α := K)
  linear_combination -11*e₁ - 2*e₂ - 15*e₃ + e₄ + (18*f + 9*g + 14*c + 15)*hp

theorem exclude_four {f g c : K}
    (e₁ : 29*f + 23*c + 16 = 0) (e₂ : 29*g + 23*c + 17 = 0)
    (e₃ : 16*f + 16*g + 9*c + 3 = 0) (e₄ : 17*f + 15*g = 0) : False := by
  have hp : (31 : K) = 0 := by simpa using CharP.cast_eq_zero K 31
  apply one_ne_zero (α := K)
  linear_combination 2*e₁ - 5*e₂ - 13*e₃ + 7*e₄ + (f + 8*g + 6*c + 3)*hp

/-- Apply the three rows of the inverse of the common coefficient matrix. -/
theorem homogeneous_zero {f g c : K}
    (e₁ : 29*f + 23*c = 0) (e₂ : 29*g + 23*c = 0)
    (e₃ : 16*f + 16*g + 9*c = 0) : f = 0 ∧ g = 0 ∧ c = 0 := by
  have hp : (31 : K) = 0 := by simpa using CharP.cast_eq_zero K 31
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -10*e₁ + 6*e₂ - 7*e₃ + (13*f - 2*g + 5*c)*hp
  · linear_combination 6*e₁ - 10*e₂ - 7*e₃ + (-2*f + 13*g + 5*c)*hp
  · linear_combination 14*e₁ + 14*e₂ - 6*e₃ - (10*f + 10*g + 19*c)*hp

#print axioms endpoint_split
#print axioms exclude_five
#print axioms exclude_four
#print axioms homogeneous_zero

end MultiplicationBudget.BReflection.Balanced.Blowup.Endpoint
