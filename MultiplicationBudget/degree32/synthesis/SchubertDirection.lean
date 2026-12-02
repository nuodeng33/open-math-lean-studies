import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Characteristic-two coefficient lemmas for the direction-degree proof.
The function-field and fixed-point arguments are in schubert-audit.md. -/
namespace MF25.SchubertDirection

variable {K : Type*} [Field K] [CharP K 2]

/-- The tenth reversed coefficient after substituting the prefix relation. -/
theorem row_ten (p₂ p₃ p₄ p₅ p₆ p₁₀ s t r : K) :
    p₁₀+p₆*s^2+p₄*t^2+p₂*(s^4+r^2)+(p₅+p₃*s+p₂*t)^2 =
    (p₁₀+p₅^2)+(p₆+p₃^2)*s^2+(p₄+p₂^2)*t^2+p₂*(s^2+r)^2 := by
  simp only [CharTwo.add_sq, mul_pow]
  ring

/-- The thirteenth reversed coefficient is a second linear form in squares. -/
theorem row_thirteen (p₂ p₃ p₅ p₇ p₉ p₁₃ s t r : K) :
    p₁₃+p₉*s^2+p₇*t^2+p₅*(s^4+r^2)+p₃*(p₅+p₃*s+p₂*t)^2 =
    (p₁₃+p₃*p₅^2)+(p₉+p₃^3)*s^2+(p₇+p₃*p₂^2)*t^2+p₅*(s^2+r)^2 := by
  simp only [CharTwo.add_sq, mul_pow]
  ring

/-- Shifting r by s² makes the incidence condition linear on its right side. -/
theorem direction_row (e₉ e₁₀ e₁₁ e₁₃ s t r : K) :
    e₁₃+s*e₁₁+t*e₁₀+r*e₉ =
    e₁₃+s*(e₁₁+s*e₉)+t*e₁₀+(s^2+r)*e₉ := by
  linear_combination -(s^2*e₉) * (CharTwo.two_eq_zero (R := K))

/-- The two nonlinear rows of the middle two-dimensional block. -/
theorem middle_rows (p₂ p₃ s t m n e₉ : K) :
    (p₂*m^2+n^2+s*m^2+p₂*m^2 = s*m^2+n^2) ∧
    (p₃*m^2+t*m^2+e₉*m+p₃*m^2 = t*m^2+e₉*m) := by
  constructor
  · linear_combination (p₂*m^2) * (CharTwo.two_eq_zero (R := K))
  · linear_combination (p₃*m^2) * (CharTwo.two_eq_zero (R := K))

/-- The two roots of the middle separable quadratic differ by b/t. -/
theorem middle_conjugate (t b m : K) (ht : t ≠ 0) :
    t*(m+b/t)^2+b*(m+b/t) = t*m^2+b*m := by
  rw [CharTwo.add_sq]
  field_simp
  linear_combination (b^2) * (CharTwo.two_eq_zero (R := K))

omit [CharP K 2]

/-- The boundary quadratic has zero value under the linear pivot ell. -/
theorem boundary_quadratic_relation (a b h₁ h₂ u v : K) :
    (a*h₂+b*h₁)*u^2+a*v^2 =
    a*(h₂*u^2+v^2)+b*(h₁*u^2) := by ring

/-- Eliminating s,t from a simultaneous zero of b11, delta and h1
gives a nonzero obstruction on the generic constants. -/
theorem three_guards_resultant (a₂ a₃ a₅ a₉ s t : K)
    (hs : a₃*s=a₂*a₃+a₅) (ht : t=a₃)
    (hz : a₉+a₅*s^2+a₃*t^2=0) :
    a₉*a₃^2+a₅*(a₂*a₃+a₅)^2+a₃^5=0 := by
  rw [← hs]
  calc
    _ = a₃^2*(a₉+a₅*s^2+a₃*t^2) := by rw [ht]; ring
    _ = 0 := by rw [hz, mul_zero]

#print axioms row_ten
#print axioms row_thirteen
#print axioms direction_row
#print axioms middle_rows
#print axioms middle_conjugate
#print axioms boundary_quadratic_relation
#print axioms three_guards_resultant

end MF25.SchubertDirection
