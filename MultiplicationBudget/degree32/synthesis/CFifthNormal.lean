import Mathlib.Tactic

namespace MF25.CFifthNormal

variable {F : Type*} [Field F] [CharZero F]

theorem normalized (u a b y v z p h m : F) (hu : u ≠ 0)
    (hh : h = a*(5*b-y)/2) (hm : m*u = -1)
    (h₁ : m*h + b + a*z + p = 0)
    (h₂ : m*v + h + z + a*p = 0)
    (h₃ : v + u*z + p = 0)
    (h₄ : 2*m*u*v + 2*v + 2*u*h + 2*z*u + p*(1+2*a*u) = 0) :
    2*u*z = -p ∧ 2*v = -p ∧ h = -a*p ∧ 2*u*b = -(a+2*u)*p ∧
      a*(2*u*y + (5*a+6*u)*p) = 0 := by
  have hv : 2*v = -p := by linear_combination h₄ - 2*u*h₂
  have hz : 2*u*z = -p := by linear_combination 2*h₃ - hv
  have hval : h = -a*p := by
    apply mul_left_cancel₀ hu
    linear_combination u*h₂ - v*hm + (hv - hz)/2
  have hb : 2*u*b = -(a+2*u)*p := by
    linear_combination 2*u*h₁ - 2*h*hm + 2*hval - a*hz
  refine ⟨hz, hv, hval, hb, ?_⟩
  linear_combination 4*u*hh - 4*u*hval + 5*a*hb

theorem zero_branch (u a b y v z p : F) (ha : a ≠ 0)
    (h₁ : b + a*z + p = 0) (h₂ : 5*b + 2*p - y = 0)
    (h₃ : u*z + v = 0)
    (h₄ : 35*a^3*z - 45*a^2*b + 15*a^2*y + 24*u*z + 24*v = 0) :
    z = 0 ∧ v = 0 ∧ y = 3*b := by
  have hy : y = 3*b - 2*a*z := by linear_combination 2*h₁ - h₂
  have hz : z = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 ha)
    linear_combination (h₄ - 24*h₃ - 15*a^2*hy)/5
  rw [hz, mul_zero, zero_add] at h₃
  exact ⟨hz, h₃, by simpa [hz] using hy⟩

#print axioms normalized
#print axioms zero_branch

end MF25.CFifthNormal
