import Mathlib.Tactic.LinearCombination

namespace MF25.AQuadraticQuartic

variable {K : Type*} [Field K] [CharZero K]

/-- The residual cubic and quartic are coprime, so no exclusions on x
are necessary. -/
theorem common_factor {x : K}
    (hc : (2*x+1)*(3*x^3 - 9*x^2 - x - 1) = 0)
    (hq : (2*x+1)*(15*x^4 - 26*x^3 - 18*x^2 - 2*x - 1) = 0) :
    2*x+1 = 0 := by
  linear_combination ((-3705*x^3 + 7337*x^2 + 3115*x - 1211)*hc
    + (741*x^2 - 2406*x + 251)*hq)/960

theorem pole_zero {Q R H Z : K}
    (e₁ : -R - 6*Q + 2*H = 0) (e₂ : -2*R - 20*Q + 4*H = 0)
    (e₃ : 12*Z = 0) (e₄ : R - H + 3*Q + Z = 0) :
    Q = 0 ∧ R = 0 ∧ H = 0 ∧ Z = 0 := by
  have hq : Q = 0 := by linear_combination (2*e₁ - e₂)/8
  have hz : Z = 0 := by linear_combination e₃/12
  have hr : R = 0 := by linear_combination e₁ + 2*e₄ - 2*hz
  exact ⟨hq, hr, by linear_combination hr + 3*hq + hz - e₄, hz⟩

/-- Eliminate T, then show that D annihilates all three coordinates. -/
theorem direction_zero {T D H Q Z : K}
    (e₁ : T + D = 0) (e₂ : D*(H-Q) = 0)
    (e₃ : T*(H-Q-Z) + D*(11*Q/4 + H/4 + 5*Z/4) = 0)
    (e₄ : -2*T*Z + D*(4*Q - 4*H) = 0)
    (hn : Q ≠ 0 ∨ H ≠ 0 ∨ Z ≠ 0) : T = 0 ∧ D = 0 := by
  have hz : D*Z = 0 := by linear_combination (e₄ + 2*Z*e₁ + 4*e₂)/2
  have hq : D*Q = 0 := by
    linear_combination (4*e₃ - 4*(H-Q-Z)*e₁ + 3*e₂ - 9*hz)/12
  have hh : D*H = 0 := by linear_combination e₂ + hq
  have hd : D = 0 := by
    rcases hn with h | h | h
    · exact (mul_eq_zero.mp hq).resolve_right h
    · exact (mul_eq_zero.mp hh).resolve_right h
    · exact (mul_eq_zero.mp hz).resolve_right h
  exact ⟨by linear_combination e₁ - hd, hd⟩

#print axioms common_factor
#print axioms pole_zero
#print axioms direction_zero

end MF25.AQuadraticQuartic
