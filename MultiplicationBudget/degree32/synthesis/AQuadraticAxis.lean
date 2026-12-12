import Mathlib.Tactic

namespace MF25.AQuadraticAxis

variable {K : Type*} [Field K] [CharZero K]

theorem first_system (X R Q Z H : K) (hx : X*H = 0)
    (h₁ : -Z/4 - X*R - 3*X*Q/4 + Q = 0)
    (h₂ : -3*R - 3*Q + 4*H = 0)
    (h₃ : -Z - 2*X*R - 3*X*Q - 4*Q = 0)
    (h₄ : -2*Q - 4*H = 0) : Q = 0 ∧ R = 0 ∧ Z = 0 ∧ H = 0 := by
  have hq : X*Q = 0 := by linear_combination -(X*h₄ + 4*hx)/2
  have hr : X*R = 0 := by linear_combination (4*hx - 3*hq - X*h₂)/3
  have hQ : Q = 0 := by linear_combination (4*h₁ - h₃ + 2*hr)/8
  have hH : H = 0 := by linear_combination -(h₄ + 2*hQ)/4
  rw [hQ, hH] at h₂
  rw [hr, hQ] at h₁
  exact ⟨hQ, by linear_combination -h₂/3, by linear_combination -4*h₁, hH⟩

theorem second_system (X R Q Z H : K)
    (h₁ : -Z/4 - X*R - 3*X*Q/4 = 0)
    (h₂ : -R/2 - 3*Q/4 = 0) (h₃ : -Q/4 = 0) (h₄ : -H = 0) :
    Q = 0 ∧ R = 0 ∧ Z = 0 ∧ H = 0 := by
  have hQ : Q = 0 := by linear_combination -4*h₃
  have hR : R = 0 := by linear_combination 6*h₃ - 2*h₂
  rw [hQ, hR] at h₁
  exact ⟨hQ, hR, by linear_combination -4*h₁, neg_eq_zero.mp h₄⟩

theorem third_system (R Q Z : K)
    (h₁ : -Z/4 - R - 3*Q/4 = 0) (h₂ : 5*R/2 + 3*Q = 0)
    (h₃ : -Z - 2*R - 3*Q = 0) : Q = 0 ∧ R = 0 ∧ Z = 0 := by
  have hR : R = 0 := by linear_combination (h₃ - 4*h₁)/2
  rw [hR] at h₂ h₃
  exact ⟨by linear_combination h₂/3, hR, by linear_combination -h₃ - h₂⟩

theorem fourth_system (R Q Z D : K)
    (h₁ : -Z/4 - R - 3*Q/4 = 0) (h₂ : 3*R/2 + 3*Q = 0)
    (h₃ : D*(5*R/2 + 3*Q) - 15*R/8 - 15*Q/4 = 0)
    (h₄ : D*(-Z - 2*R - 3*Q) + 5*Z/2 + 4*R + 3*Q = 0) :
    Q = 0 ∧ R = 0 ∧ Z = 0 := by
  have hR : R = -2*Q := by linear_combination 2*h₂/3
  rw [hR] at h₁ h₃ h₄
  have hZ : Z = 5*Q := by linear_combination -4*h₁
  rw [hZ] at h₄
  have hQ : Q = 0 := by linear_combination 2*(h₄ - 2*h₃)/15
  exact ⟨hQ, by rw [hR, hQ, mul_zero], by rw [hZ, hQ, mul_zero]⟩

theorem fifth_system (R Q Z D M : K) (hR : R = 0)
    (h₁ : -Z/4 - R - 3*Q/4 = 0) (h₂ : 3*Q - 3*M*Q/4 = 0)
    (h₃ : D*(-Z - 2*R - 3*Q) + 5*Z/2 + 4*R + 3*Q +
      M*(-3*Z/2 + 9*Q/4) - M^2*Q/4 = 0) :
    Q = 0 ∧ R = 0 ∧ Z = 0 := by
  rw [hR] at h₁ h₃
  have hZ : Z = -3*Q := by linear_combination -4*h₁
  rw [hZ] at h₃
  have hQ : Q = 0 := by linear_combination 2*(h₃ + (23 - M)*h₂/3)/37
  exact ⟨hQ, hR, by rw [hZ, hQ, mul_zero]⟩

#print axioms first_system
#print axioms second_system
#print axioms third_system
#print axioms fourth_system
#print axioms fifth_system

end MF25.AQuadraticAxis
