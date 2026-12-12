import Mathlib.Tactic.Ring

namespace MF25.QuarterJet

variable {R : Type*} [CommRing R]

/-- First component of the jet of C * (D + a * C + U) + V. -/
theorem first_readout (a C D U C₁ D₁ U₁ V₁ : R) :
    let P := D + 2*a*C + U
    C₁*(D + a*C + U) + C*(D₁ + a*C₁ + U₁) + V₁ =
      P*C₁ + C*(D₁ + U₁) + V₁ := by
  dsimp
  ring

/-- Mixed component, including both orders of the product of first components. -/
theorem mixed_readout (a C D U C₁ D₁ U₁ C₂ D₂ U₂ h D₃ : R) :
    let P := D + 2*a*C + U
    h*(D + a*C + U) + C*(D₃ + a*h) + C₁*(D₂ + a*C₂ + U₂) + C₂*(D₁ + a*C₁ + U₁) =
      P*h + C*D₃ + C₁*(D₂ + U₂) + C₂*(D₁ + U₁) + 2*a*C₁*C₂ := by
  dsimp
  ring

/-- Substitute the linear coefficient H of D₃ into the highest mixed coefficient. -/
theorem highest_mixed (h x₁ x₂ m₁ m₂ : R) :
    let H := h + x₁*m₂ + x₂*m₁ - 2*x₁*x₂
    h + 2*H + x₁*m₂ + x₂*m₁ + m₁*(x₂ + m₂) + m₂*(x₁ + m₁) =
      3*h + 4*(x₁*m₂ + x₂*m₁) - 4*x₁*x₂ + 2*m₁*m₂ := by
  dsimp
  ring

/-- Eliminate y without dividing, even at a zero of the first coefficient. -/
theorem bilinear_eliminate (a b c d e f g k x y : R)
    (h₁ : (a*x + b)*y = c*x + d) (h₂ : (e*x + f)*y = g*x + k) :
    (e*c - a*g)*x^2 + (e*d + f*c - a*k - b*g)*x + (f*d - b*k) = 0 := by
  calc
    _ = (e*x + f)*(c*x + d) - (a*x + b)*(g*x + k) := by ring
    _ = 0 := by rw [← h₁, ← h₂]; ring

/-- On the locus where the first coefficient is a unit, each quadratic
root gives exactly one y, computed with the inverse of that unit. -/
theorem bilinear_recover (a b c d e f g k x y : R) (hu : IsUnit (a*x + b)) :
    (a*x + b)*y = c*x + d ∧ (e*x + f)*y = g*x + k ↔
      (e*c - a*g)*x^2 + (e*d + f*c - a*k - b*g)*x + (f*d - b*k) = 0 ∧
      y = (↑hu.unit⁻¹ : R)*(c*x + d) := by
  have hy : (a*x + b)*y = c*x + d ↔ y = (↑hu.unit⁻¹ : R)*(c*x + d) := by
    change (↑hu.unit : R)*y = _ ↔ _
    rw [← hu.unit.mul_right_inj (b := y), Units.mul_inv_cancel_left]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨bilinear_eliminate a b c d e f g k x y h₁ h₂, hy.mp h₁⟩
  · rintro ⟨hq, hr⟩
    have h₁ := hy.mpr hr
    refine ⟨h₁, hu.mul_right_inj.mp ?_⟩
    apply sub_eq_zero.mp
    calc
      _ = (e*x + f)*((a*x + b)*y) - (a*x + b)*(g*x + k) := by ring
      _ = 0 := by rw [h₁, ← hq]; ring

#print axioms first_readout
#print axioms mixed_readout
#print axioms highest_mixed
#print axioms bilinear_eliminate
#print axioms bilinear_recover

end MF25.QuarterJet
