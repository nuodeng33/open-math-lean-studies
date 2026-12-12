import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace MF25.ReflectionTenthWide31

variable {K : Type*} [Field K] [CharP K 31]

/-- On the normalized slice a = s = 1, the first row fixes x.
The remaining quadratic and cubic admit a Bezout certificate modulo 31. -/
theorem normalized_impossible {d x : K}
    (h₁ : 12 + 26*d + 13*x = 0)
    (h₂ : 30 + 7*d + 19*x + 5*d^2 + 5*d*x + 6*x^2 = 0)
    (h₃ : 2 + 24*d + 23*d^2 + 19*d^3 = 0) : False := by
  have hp : (31 : K) = 0 := by simpa using CharP.cast_eq_zero K 31
  have hx : x + 2*d - 11 = 0 := by
    linear_combination 12*h₁ - (5*x + 10*d + 5)*hp
  have hq : 19*d^2 - 240*d + 965 = 0 := by
    linear_combination h₂ - (-7*d + 6*x + 85)*hx
  apply one_ne_zero (α := K)
  linear_combination (-12*d^2 + d + 1)*hq + (12*d + 14)*h₃
    - (111*d^3 - 361*d^2 + 35*d + 32)*hp

/-- The wide boundary forces t and d to vanish, with no restriction on a. -/
theorem boundary_zero {a d t : K}
    (h₁ : 19*d^3 + 24*t^4 = 0)
    (h₂ : 5*a*d^2 + 11*36*t^5 = 0)
    (h₃ : 26*a*d + 26*d^2*t = 0) : t = 0 ∧ d = 0 := by
  have hp : (31 : K) = 0 := by simpa using CharP.cast_eq_zero K 31
  have ha : a*d + d^2*t = 0 := by
    linear_combination 6*h₃ - 5*(a*d + d^2*t)*hp
  have ht5 : t^5 = 0 := by
    linear_combination 19*(19*h₂ - 95*d*ha + 5*t*h₁) - 4685*t^5*hp
  have ht : t = 0 := Classical.byContradiction fun h => pow_ne_zero 5 h ht5
  have hd3 : d^3 = 0 := by
    linear_combination 18*h₁ - 432*t^3*ht - 11*d^3*hp
  exact ⟨ht, Classical.byContradiction fun h => pow_ne_zero 3 h hd3⟩

#print axioms normalized_impossible
#print axioms boundary_zero

end MF25.ReflectionTenthWide31
