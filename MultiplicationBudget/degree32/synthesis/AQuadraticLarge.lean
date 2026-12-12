import Mathlib.Tactic.LinearCombination

namespace MF25.AQuadraticLarge

variable {K : Type*} [Field K] [CharZero K]

/-- After substitution, row 1 relates Z to Q + 4*Y. Row 4 then kills
the terms of row 5 involving that combination and Z. -/
theorem finite_zero {x B Q Y Z : K} (hb : B = (2*x-1)*Q/3)
    (e₁ : 3*B/4 + (2*x-1)*Y + 3*Z/8 = 0)
    (e₂ : -6*B - 3*Q/4 - x*Z + 3*Y - 5*Z/4 = 0)
    (_e₃ : (x^2-x+1/8)*Q + (4*x^2+2*x-1/2)*Y + (x^2/2-x/2+1/16)*Z = 0)
    (e₄ : (-2*x^2+x/2)*(Q+4*Y) = 0)
    (e₅ : (-2*x^2+x/2-1/4)*Q + (-8*x^2+2*x)*Y + (4*x^2-x)*Z = 0) :
    Q = 0 ∧ Y = 0 ∧ Z = 0 := by
  have hz : 2*(2*x-1)*(Q+4*Y) + 3*Z = 0 := by linear_combination 8*e₁ - 6*hb
  have hxz : (4*x^2-x)*Z = 0 := by
    linear_combination ((4*x^2-x)*hz + 4*(2*x-1)*e₄)/3
  have hq : Q = 0 := by linear_combination 4*(e₄ + hxz - e₅)
  subst Q
  have hb0 : B = 0 := by linear_combination hb
  subst B
  have hxy : x*(4*x-1)*Y = 0 := by linear_combination -e₄/2
  rcases mul_eq_zero.mp hxy with hx | hy
  · rcases mul_eq_zero.mp hx with h | h
    · subst x
      exact ⟨rfl, by linear_combination -10*e₁ - 3*e₂, by linear_combination -24*e₁ - 8*e₂⟩
    · have hx' : x = 1/4 := by linear_combination h/4
      rw [hx'] at e₁ e₂
      exact ⟨rfl, by linear_combination 4*e₁ + e₂, by linear_combination 8*e₁ + 4*e₂/3⟩
  · exact ⟨rfl, hy, by linear_combination 8*(e₁ - (2*x-1)*hy)/3⟩

theorem infinity_zero {Q Y Z B : K}
    (hq : 2*Q = 0) (hy : 2*Y = 0) (hz : -Z = 0)
    (hb : -9*Z/4 - 9*Q/4 + 9*Y - 6*B = 0) :
    Q = 0 ∧ Y = 0 ∧ Z = 0 ∧ B = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination hq/2
  · linear_combination hy/2
  · linear_combination -hz
  · linear_combination (18*hz - 9*hq + 36*hy - 8*hb)/48

#print axioms finite_zero
#print axioms infinity_zero

end MF25.AQuadraticLarge
