import Mathlib.Tactic

namespace MF25.AQuarticExceptional

variable {R : Type*} [CommRing R]

theorem product_identity (a b h k p q z : R) (hp : p = 4*a + h) (hq : q = 4*b + k)
    (hz : z = 12*a*b + 3*(a*k + b*h)) :
    3*h*k = 3*p*q - 4*z := by
  rw [hp, hq, hz]
  ring

theorem exceptional_identity (a b h k p q z : R) (hp : p = 4*a + h) (hq : q = 4*b + k)
    (hz : z = 12*a*b + 3*(a*k + b*h)) :
    20*a*b - z - (5*a - p)*q - (5*b - q)*p = 2*h*k := by
  rw [hp, hq, hz]
  ring

/-- Recover the scaled coordinate without assuming that h or k is a unit. -/
theorem recover_omega (a b h k m n ω M N G : R)
    (hM : M = m + h*ω) (hN : N = n + k*ω)
    (hG : G = (2*b + k)*m + (2*a + h)*n + 2*(a*k + b*h)*ω) :
    (2*b + k)*M + (2*a + h)*N - G = 2*h*k*ω := by
  rw [hM, hN, hG]
  ring

theorem half_coordinates {K : Type*} [Field K] [CharZero K]
    (a b m n d f j : K) (hd : d = m/2) (hf : f = n/2) :
    -4*(a*f + b*d) - j - a*n - b*m + 2*(-j + a*n + b*m) + 4*(a*n + b*m) =
      3*(-j + a*n + b*m) := by
  rw [hd, hf]
  ring

#print axioms product_identity
#print axioms exceptional_identity
#print axioms recover_omega
#print axioms half_coordinates

end MF25.AQuarticExceptional
