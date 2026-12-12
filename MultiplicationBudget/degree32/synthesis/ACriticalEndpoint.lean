import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MF25.ACriticalEndpoint

theorem orientation_det (d w u c : ℝ) :
    Matrix.det !![-d, 2*w, 0; 0, -2*w, 2*u; 0, -2*c, 0] = -4*d*c*u := by
  rw [Matrix.det_fin_three]
  simp
  ring

theorem orientation_sign {d u K : ℝ} (c X : ℝ) (hd : d ≠ 0) (hu : u ≠ 0) (hk : K ≠ 0) :
    0 < -4*d*c*u * (-(2*d)*X)/(K^12*u) ↔ 0 < c*X := by
  have he : -4*d*c*u * (-(2*d)*X)/(K^12*u) = (8*d^2/K^12)*(c*X) := by
    field_simp
    ring
  have hp : 0 < K^12 := by
    rw [show 12 = 6*2 by decide, pow_mul]
    exact sq_pos_of_ne_zero (pow_ne_zero 6 hk)
  rw [he, mul_pos_iff_of_pos_left (div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hd)) hp)]

/-- Elimination requires no nonvanishing condition on C. -/
theorem critical_equation {x y B C D : ℝ} (h₁ : B*y + C*x + x^7 = 0)
    (h₂ : C*y + D*x + 7*y*x^6 = 0) :
    x*(B*D - (C+x^6)*(C+7*x^6)) = 0 := by
  linear_combination B*h₂ - (C+7*x^6)*h₁

theorem count : (1 : ℕ) + 12 + 22 + 63 + 9 + 1 = 108 := by norm_num

theorem quadratic_substitution (x y K r : ℝ) {L : ℝ} (hl : L ≠ 0) :
    K*(-x/(2*L))^2 + y*(-x/(2*L)) + r =
      (K*x^2 - 2*L*y*x + 4*L^2*r)/(4*L^2) := by
  field_simp
  ring

#print axioms orientation_det
#print axioms orientation_sign
#print axioms critical_equation
#print axioms count
#print axioms quadratic_substitution

end MF25.ACriticalEndpoint
