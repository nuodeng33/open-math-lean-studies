import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace MF25.CHorizontalNull

/-- Elimination uses no division and remains valid when ξ₃ vanishes. -/
theorem horizontal_relation {R : Type*} [CommRing R] {ξ₃ ξ₅ ξ₆ ξ₈ u v : R}
    (h₅ : ξ₅ + u*ξ₃ = 0) (h₆ : ξ₆ + v*ξ₃ = 0)
    (h₈ : ξ₈ + u*ξ₆ + v*ξ₅ = 0) : ξ₃*ξ₈ = 2*ξ₅*ξ₆ := by
  linear_combination ξ₃*h₈ - ξ₆*h₅ - ξ₅*h₆

variable {K : Type*} [Field K] [CharZero K]

theorem recover_y {a b y : K} (ha : a ≠ 0) (he : 5*a^3*(-3*b+y)/32 = 0) :
    y = 3*b := by
  apply mul_left_cancel₀ (pow_ne_zero 3 ha)
  linear_combination 32*he/5

theorem exclude_nonzero_b {b c : K} (hb : b ≠ 0) (h₁ : -10*b^3*c^2 = 0)
    (h₂ : 15*b^3*(-b^8 + 4*c^3)/8 = 0) : False := by
  apply pow_ne_zero 11 hb
  linear_combination -8*h₂/15 - 2*c*h₁/5

#print axioms horizontal_relation
#print axioms recover_y
#print axioms exclude_nonzero_b

end MF25.CHorizontalNull
