import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace MF25.AQuadraticEndpoint

variable {K : Type*} [Field K]

theorem endpoint_zero [CharZero K] {X Y R : K}
    (h₁ : -X*(X^2 + 3*Y)*R = 0)
    (h₂ : 3*Y*(2*X^2 + Y)*R/2 = 0)
    (h₃ : -R^3/4 + 6*R*X^3*Y + 6*R*X*Y^2 = 0) : R = 0 := by
  have hc : R^3 = 0 := by
    linear_combination -4*h₃ - 24*Y*h₁/5 + 32*X*h₂/5
  exact Classical.byContradiction fun h => pow_ne_zero 3 h hc

theorem scaled_zero {x y d : K} (hx : x ≠ 0)
    (hy : (y/x^2)^2 = 0) (hd : (d/x^6)^2 = 0) : y = 0 ∧ d = 0 := by
  constructor
  · by_contra h
    exact pow_ne_zero 2 (div_ne_zero h (pow_ne_zero 2 hx)) hy
  · by_contra h
    exact pow_ne_zero 2 (div_ne_zero h (pow_ne_zero 6 hx)) hd

theorem even_weight {n2 k : ℤ} (hk : k + 4*n2 = 6*n2) : Even k := by
  exact ⟨n2, by omega⟩

theorem row_difference {R : Type*} [CommRing R] (x e4 e5 e6 : R) :
    (e5 + 2*e6) - (4*e4 - (x-1)*e5) = 2*(e6 - 2*e4) + x*e5 := by
  ring

theorem coefficient_at_zero [CharZero K] {x : K} (hx : x = 0) :
    -5*(2*x+1)/2 + (x+3)*(2*x-1)/2 = -4 := by
  subst x
  norm_num

#print axioms endpoint_zero
#print axioms scaled_zero
#print axioms even_weight
#print axioms row_difference
#print axioms coefficient_at_zero

end MF25.AQuadraticEndpoint
