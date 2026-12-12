import Mathlib.Tactic.LinearCombination

namespace MF25.ReflectionGapNorm

variable {R : Type*} [CommRing R]

/-- Clearing the leading coefficient requires no inverse, even for H = 0. -/
theorem scaled_norm {H v d e a b : R} (hv : H*v^2 = d + e*v)
    (hz : a + b*v = 0) : H*a^2 + e*a*b - d*b^2 = 0 := by
  linear_combination b^2*hv + (H*(a - b*v) + e*b)*hz

theorem quadratic_norm {v d e a b : R} (hv : v^2 = d + e*v)
    (hz : a + b*v = 0) : a^2 + e*a*b - d*b^2 = 0 := by
  simpa using scaled_norm (H := 1) (by rw [one_mul, hv] : 1*v^2 = d + e*v) hz

/-- Once the first norm has been reduced to c₀ + c₁*x, eliminate x as well. -/
theorem iterated_norm {v x s d₀ d₁ e₀ e₁ a₀ a₁ b₀ b₁ c₀ c₁ : R}
    (hv : v^2 = d₀ + d₁*x + (e₀ + e₁*x)*v) (hx : x^2 = s)
    (hz : (a₀ + a₁*x) + (b₀ + b₁*x)*v = 0)
    (hc : (a₀ + a₁*x)^2 + (e₀ + e₁*x)*(a₀ + a₁*x)*(b₀ + b₁*x)
        - (d₀ + d₁*x)*(b₀ + b₁*x)^2 = c₀ + c₁*x) :
    c₀^2 - s*c₁^2 = 0 := by
  have h₁ := hc.symm.trans (quadratic_norm hv hz)
  have h₂ : x^2 = s + 0*x := by simpa using hx
  simpa using quadratic_norm h₂ h₁

/-- Complete the square in the rationally normalized conic. -/
theorem normalized_conic {F : Type*} [Field F] [CharZero F] {H x : F}
    (h : 5*H^2 + 220*H + 15*x^2 + 143 = 0) :
    (-H/2 - 11)^2 + 3*(x/2)^2 = 2277/20 := by
  linear_combination h/20

#print axioms scaled_norm
#print axioms quadratic_norm
#print axioms iterated_norm
#print axioms normalized_conic

end MF25.ReflectionGapNorm
