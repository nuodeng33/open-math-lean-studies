import Mathlib.Tactic

namespace MF25.ReflectionTenthProjection

variable {K : Type*} [Field K] [CharZero K]

theorem double_root (f J B t : K) (hf : f ≠ 0)
    (hr : -f * t ^ 2 + J * t + B = 0) (hd : J - 2 * f * t = 0) :
    J ^ 2 + 4 * f * B = 0 ∧ t = J / (2 * f) := by
  constructor
  · linear_combination 4 * f * hr + (J - 2 * f * t) * hd
  · rw [eq_div_iff (mul_ne_zero two_ne_zero hf)]
    linear_combination -hd

theorem eliminate_c {R : Type*} [CommRing R] (f J B t s c C U : R)
    (h₁ : 2 * s * c = f * t ^ 2 - J * t - B)
    (h₂ : (J - 2 * f * t - C) * c = 8 * t ^ 3 + U) :
    (J - 2 * f * t - C) * (f * t ^ 2 - J * t - B) - 2 * s * (8 * t ^ 3 + U) = 0 := by
  linear_combination 2 * s * h₂ - (J - 2 * f * t - C) * h₁

/-- The degree-three coefficient can vanish, so no degree assumption is made. -/
theorem cubic_expansion {R : Type*} [CommRing R] (f J B t s C U : R) :
    (J - 2 * f * t - C) * (f * t ^ 2 - J * t - B) - 2 * s * (8 * t ^ 3 + U) =
      -2 * (f ^ 2 + 8 * s) * t ^ 3 + f * (3 * J - C) * t ^ 2 +
      (2 * f * B - J ^ 2 + C * J) * t + (C - J) * B - 2 * s * U := by
  ring

theorem solve_u {F : Type*} [Field F] (f u x s U : F)
    (he : f * u - x * s + U = 0) (hf : f ≠ 0) : u = (x * s - U) / f := by
  rw [eq_div_iff hf]
  linear_combination he

theorem solve_s {F : Type*} [Field F] (f u x s U : F)
    (he : f * u - x * s + U = 0) (hx : x ≠ 0) : s = (f * u + U) / x := by
  rw [eq_div_iff hx]
  linear_combination -he

#print axioms double_root
#print axioms eliminate_c
#print axioms cubic_expansion
#print axioms solve_u
#print axioms solve_s

end MF25.ReflectionTenthProjection
