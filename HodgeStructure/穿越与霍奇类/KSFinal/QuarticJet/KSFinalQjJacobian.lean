import KSFinalQjCriterion

namespace KSFinal
noncomputable section
namespace QuarticJet
open Polynomial

variable {R : Type*} [CommRing R] {H : ℕ} {u b c d e : R}

/-- Each binary block has no nonzero simultaneous gradient zero. -/
theorem smooth_block {K : Type*} [Field K] [CharZero K] {x z : K}
    (hx : z ^ 3 + 3 * x ^ 2 * z = 0)
    (hz : x ^ 3 + 3 * x * z ^ 2 = 0) : x = 0 ∧ z = 0 := by
  have h1 : z * (z ^ 2 + 3 * x ^ 2) = 0 :=
    (show z * (z ^ 2 + 3 * x ^ 2) = z ^ 3 + 3 * x ^ 2 * z by ring).trans hx
  have h2 : x * (x ^ 2 + 3 * z ^ 2) = 0 :=
    (show x * (x ^ 2 + 3 * z ^ 2) = x ^ 3 + 3 * x * z ^ 2 by ring).trans hz
  rcases mul_eq_zero.mp h1 with h1 | h1
  · subst z
    simpa using hz
  rcases mul_eq_zero.mp h2 with h2 | h2
  · subst x
    simpa using hx
  have he : (8 : K) * x^2 = 0 := by linear_combination 3 * h1 - h2
  have xx := (mul_eq_zero.mp he).resolve_left (by norm_num)
  have hh : x = 0 := by simpa using xx
  subst x
  simpa using hx

/-- Substitute x=z=T, y=w=1. The mixed term is T^2, whereas
a linear form times any central partial has no term of degree two. -/
def jacobianLine (a b c d : R) : R[X] :=
  (C a + C b * X) * (4 * X ^ 3) + (C c + C d * X) * 4

theorem jacobian_misses (a b c d : R) :
    (jacobianLine a b c d).coeff 2 = 0 := by
  have he : jacobianLine a b c d = C (4*c) + C (4*d) * X +
      C (4*a) * X ^ 3 + C (4*b) * X ^ 4 := by
    simp only [jacobianLine,map_mul,map_ofNat]
    ring
  rw [he]
  simp only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
  norm_num

theorem first_term [Nontrivial R] (a b c d : R) :
    (X : R[X]) ^ 2 ≠ jacobianLine a b c d := by
  intro h
  have hc := congrArg (fun f : R[X] => f.coeff 2) h
  simp [jacobian_misses] at hc

end QuarticJet
end
end KSFinal
