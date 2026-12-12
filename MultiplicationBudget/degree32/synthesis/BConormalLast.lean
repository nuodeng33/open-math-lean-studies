import Mathlib.Tactic

namespace MF25.BConormalLast

/-- The first two scalar equations suffice to eliminate the mixed terms. -/
theorem conormal {K : Type*} [Field K] [CharZero K]
    (M N p a b f g r L3 L5 L6 L8 : K)
    (hf : f = M/3 - a/3) (hg : g = N/3 - b/3)
    (h₁ : 0 = (5*M*N - 4*M*b - 4*N*a + 21*a*b - 6*p + 30*r)/9)
    (h₂ : 0 = (M*N - 5*M*b - 5*N*a + 21*a*b + 6*r)/18) :
    let χ := (-M*N - 3*M*b - 3*N*a + 15*a*b + 2*p)/6
    L8 + a*L6 + b*L5 + χ*L3 = 0 →
    L8 + f*L6 + g*L5 + r*L3 = 0 →
    -4*M*N*L3 + 6*M*L6 + 6*N*L5 + 24*L8 + 38*p*L3/7 = 0 := by
  intro χ hχ hr
  unfold χ at hχ
  rw [hf, hg] at hr
  linear_combination 6*hχ + 18*hr + L3*(36*h₁ + 18*h₂)/7

theorem force_zero {R : Type*} [CommRing R] (t w : R)
    (h₁ : w*t^2 = 0) (h₂ : w*(3*t^2 + 3*t + 1) = 0) : w = 0 := by
  linear_combination (9*t + 6)*h₁ + (1 - 3*t)*h₂

theorem contradiction {R : Type*} [CommRing R] [Nontrivial R] (c : R)
    (h₁ : -1 = -6*c) (h₂ : 0 = 1*c) : False := by
  apply one_ne_zero (α := R)
  linear_combination -h₁ - 6*h₂

#print axioms conormal
#print axioms force_zero
#print axioms contradiction

end MF25.BConormalLast
