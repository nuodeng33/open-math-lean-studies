import Mathlib.Tactic

namespace MF25.AShiftZeroAxis

variable {F : Type*} [Field F] [CharZero F]

theorem first_axis (u w l K R g : F) (hu : u ≠ 0) (hw : w ≠ 0) (hl : l ≠ 0)
    (h₁ : 2*u*w + l*R = 0) (h₂ : K*w^2 = 6*u*l^2) (h₃ : K*u*R = -6*w*l^2)
    (hg : g = -2*l^2)
    (he : K^2*R^3/4 + 2*K*w^2*l*R + 4*u^2*w*l^2 + 2*u*l*g*R = 0) : False := by
  have hrel : u^2*R = -w^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hl)
    linear_combination (w^2*h₃ - u*R*h₂) / 6
  have hsq : K^2*R^3/4 = -36*u^2*w*l^2 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hu) hw)
    linear_combination (K*u*R - 6*w*l^2)*w*R*h₃/4 +
      9*l^4*R*hrel + 9*u^2*l^2*(2*u*w - l*R)*h₁
  rw [hsq, hg] at he
  apply mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu) hw) (pow_ne_zero 2 hl)
  linear_combination (-he + 2*l*R*h₂ + 8*u*l^2*h₁) / 48

theorem second_axis (T c e d : F) (ht : T ≠ 0)
    (h₁ : -4*T - 2*c = 0) (h₂ : c + e*d = 0) (h₃ : -4*c + 4*e*d = 0) : False := by
  apply ht
  linear_combination (-4*h₁ - 4*h₂ + h₃) / 16

theorem third_axis (G r u w : F) (hg : G ≠ 0) (hr : r ≠ 0)
    (h₁ : G*(r + 8*G*u*w) = 0) (h₂ : G*((2-G)*r + 20*G*u*w) = 0) :
    G = -1/2 ∧ r = 4*u*w := by
  have h₃ := (mul_eq_zero.mp h₁).resolve_left hg
  have h₄ := (mul_eq_zero.mp h₂).resolve_left hg
  have hG : G = -1/2 := by
    apply mul_right_cancel₀ hr
    linear_combination 5 * h₃ / 2 - h₄
  rw [hG] at h₃
  exact ⟨hG, by linear_combination h₃⟩

#print axioms first_axis
#print axioms second_axis
#print axioms third_axis

end MF25.AShiftZeroAxis
