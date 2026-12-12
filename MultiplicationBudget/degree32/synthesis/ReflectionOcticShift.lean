import Mathlib.Tactic

namespace MF25.ReflectionOcticShift

variable {K : Type*} [Field K] [CharZero K]

theorem shift_identity (a b y w : K) :
    (12*a*b + a*w/4 + b*y/4) + (4*b + w/12)*(-3*a - y/8) -
      (y/12)*(-3*b - w/8) = 0 := by
  ring

theorem trivial_direction (b g r w c t : K) (h₁ : 2*r = 0)
    (h₂ : -3*b - w/8 = 0) (h₃ : 6*b - g + w/4 = 0)
    (h₄ : (-4*c + 32)*b - (2*t + 2)*g - 4*r + (4*b + w/12)*(2*c + 4) = 0) :
    b = 0 ∧ g = 0 ∧ r = 0 ∧ w = 0 := by
  have hr := (mul_eq_zero.mp h₁).resolve_left two_ne_zero
  have hw : w = -24*b := by linear_combination -8 * h₂
  have hg : g = 0 := by linear_combination -2 * h₂ - h₃
  rw [hw, hg, hr] at h₄
  have hb : b = 0 := by linear_combination h₄ / 40
  exact ⟨hb, hg, hr, by rw [hw, hb, mul_zero]⟩

omit [CharZero K] in
theorem square_obstruction (s r c t : K) (hs : s ≠ 0)
    (h₂ : (2*c + 4)*s + r^2 = 0)
    (h₃ : (-3*t^2 - 6*t - 4*c - 1)*s - 2*r^2 = 0) :
    (3*t + 3)^2 = 30 := by
  apply mul_right_cancel₀ hs
  linear_combination -6 * h₂ - 3 * h₃

#print axioms shift_identity
#print axioms trivial_direction
#print axioms square_obstruction

end MF25.ReflectionOcticShift
