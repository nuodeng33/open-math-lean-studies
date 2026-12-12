import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace MF25.ReflectionDoubleDivision

variable {R : Type*} [CommRing R]

/-- Shift the divisor by c and track the quotient and remainder exactly. -/
theorem shifted_division (T V J r c : R) :
    T^2 * V + T * J + r =
      (T + c) * (T * V + J - c * V) + (r - c * J + c^2 * V) := by
  ring

/-- The last line collects the terms in the span of V, G, M and 1.
The coefficient of U cancels after expanding W. -/
theorem double_division (V U M L G h Z α β : R) (hG : V - U * M = G + h * Z) :
    let C := V - α * U - β
    let T := M * V + L
    let W := -α * G + 2 * α^2 * U + β * M
    C * T + α * C^2 + C * W - T * V =
      α * (h * Z * V - U * L) - β * L + α^2 * U * G - α^3 * U^2 + α * β * h * Z
        + (-3 * α * β * V + 2 * α * β * G - β^2 * M + α * β^2) := by
  dsimp
  linear_combination α * (V + β) * hG

/-- Eliminate a variable when the coefficient is nonzero in the field. -/
theorem eliminate {F : Type*} [Field F] {A x y : F} (e : A * x = y) (hA : A ≠ 0) :
    x = y / A := by
  exact (eq_div_iff hA).mpr ((mul_comm x A).trans e)

#print axioms shifted_division
#print axioms double_division
#print axioms eliminate

end MF25.ReflectionDoubleDivision
