import Mathlib.Tactic

namespace MF25.CFifthQuartic

variable {K : Type*} [Field K] [CharZero K]

theorem leading_nonzero (u a B : K) (ha : 2*u = 5*a) (hu : u ≠ 0)
    (he : 60*a - 5*B - 24*u = 0) : B = 0 ∧ 6*a + 7*B - 12*u ≠ 0 := by
  have hb : B = 0 := by linear_combination -(he + 12*ha)/5
  refine ⟨hb, ?_⟩
  intro hz
  rw [hb] at hz
  apply hu
  linear_combination -(5*hz + 6*ha)/48

theorem cancel_repeat {R : Type*} [CommRing R] (N H a p v w : R)
    (h₁ : v + w + N*(H+a*p) = 0) (h₂ : v + w + 2*N*(H+a*p) = 0) :
    v + w = 0 ∧ N*(H+a*p) = 0 := by
  constructor
  · linear_combination 2*h₁ - h₂
  · linear_combination h₂ - h₁

theorem four_rows (H b v q : K)
    (h₁ : -H - 2*b + 4*v = 0) (h₂ : -3*H + 24*b = 0)
    (h₃ : -6*b + 9*q = 0) (h₄ : -H - 8*b + 8*q = 0) :
    H = 0 ∧ b = 0 ∧ v = 0 ∧ q = 0 := by
  have hb : b = 0 := by linear_combination (3*h₂ - 9*h₄ + 8*h₃)/96
  rw [hb] at h₁ h₂ h₃
  have hh : H = 0 := by linear_combination -h₂/3
  rw [hh] at h₁
  exact ⟨hh, hb, by linear_combination h₁/4, by linear_combination h₃/9⟩

#print axioms leading_nonzero
#print axioms cancel_repeat
#print axioms four_rows

end MF25.CFifthQuartic
