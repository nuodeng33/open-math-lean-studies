import Mathlib.Tactic

namespace MF25.AQuadricInfinity

variable {K : Type*} [Field K] [CharZero K]

def F (l p q u w : K) : K := l^3*(p*w + q*u) - (p*q/2)*l^4 - 2*l^2*u*w

theorem factor_u (l p q u w T : K) (he : 2*u*w = T*l^2) :
    u * F l p q u w = l^3*(u-p*l/2)*(q*u-T*l) := by
  unfold F
  linear_combination (p*l^3/2 - l^2*u)*he

theorem factor_w (l p q u w T : K) (he : 2*u*w = T*l^2) :
    w * F l p q u w = l^3*(w-q*l/2)*(p*w-T*l) := by
  unfold F
  linear_combination (q*l^3/2 - l^2*w)*he

theorem disjoint_factors (l p q u T : K) (hne : p*q ≠ 2*T) (hl : l ≠ 0) :
    ¬ (u-p*l/2 = 0 ∧ q*u-T*l = 0) := by
  rintro ⟨h₁, h₂⟩
  apply hne
  apply mul_right_cancel₀ hl
  linear_combination 2*h₂ - 2*q*h₁

theorem count : (34 : ℕ) - (2*5 + 2) = 22 := by decide

theorem lower_bound (m s : ℕ) (he : (m : ℤ) - (s : ℤ) = -4) : 4 ≤ s := by omega

end MF25.AQuadricInfinity
