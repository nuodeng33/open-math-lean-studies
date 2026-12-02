import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

namespace MF25.DeepPole
open Polynomial

/-- Clearing the cubic pole at zero gives the actual length-seven angular
algebra. The polynomial has nonzero constant, so zero is not an added angle. -/
theorem angular_length {K : Type*} [Field K] (P : K[X]) (hp : P.natDegree ≤ 6)
    (a : K) (ha : a ≠ 0) :
    Module.finrank K (K[X] ⧸ Ideal.span {C a * X^7 + P}) = 7 := by
  rw [finrank_quotient_span_eq_natDegree, natDegree_add_eq_left_of_natDegree_lt]
  · simp [natDegree_C_mul ha]
  · simp only [natDegree_C_mul ha, natDegree_pow, natDegree_X, mul_one]
    omega

theorem angular_nonzero {K : Type*} [Field K] (P : K[X]) (a : K)
    (h : P.eval 0 ≠ 0) : (C a * X^7 + P).eval 0 ≠ 0 := by
  simpa using h

/-- The transverse delta derivative uses the difference of the projected
third and fifth cubic coefficients. -/
theorem transverse (K L k l T₅ T₆ n : ℚ) (hr : K*T₅=L*T₆) :
    T₅*(k*L+l*K) - (n+k*T₅+l*T₆)*L = -n*L := by
  linear_combination l*hr

/-- Two normalized residuals at a dominant quadratic shift force the same
nonsplit real quadratic in the residue. -/
theorem no_real_shift {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (u v : F) (h₆ : 12*u^2+36*u+16*v-5=0)
    (h₃ : 12*u^2-84*u-16*v+39=0) : False := by
  nlinarith [sq_nonneg (u-1)]

#print axioms angular_length
#print axioms angular_nonzero
#print axioms transverse
#print axioms no_real_shift
end MF25.DeepPole
