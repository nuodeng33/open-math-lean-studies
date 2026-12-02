import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Separable

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The last linear coordinate of the exceptional four-plane, including
its characteristic-two separable fibre algebra of length two. -/
namespace MF25.VerticalNext
open Polynomial
variable {K : Type*} [Field K] [CharP K 2]



theorem derivative_square_zero (D : K →+ K) (prod : ∀ x y : K, D (x*y) = x*D y + y*D x) (x : K) : D (x^2) = 0 := by
  rw [pow_two, prod]
  simp only [← two_mul, CharTwo.two_eq_zero (R := K), zero_mul]

/-- The pivot cannot vanish if the partial at A9 extends to the residue field. -/
theorem unit_pivot_residue (D : K →+ K) (prod : ∀ x y : K, D (x*y) = x*D y + y*D x) (a₉ a₅ a₃ s t : K)
    (h₉ : D a₉ = 1) (h₅ : D a₅ = 0) (h₃ : D a₃ = 0) :
    a₉+a₅*s^2+a₃*t^2 ≠ 0 := by
  intro dead
  have h := congrArg D dead
  simp only [map_add, prod, derivative_square_zero D prod, h₉, h₅, h₃,
    mul_zero, add_zero, map_zero] at h
  exact one_ne_zero h

/-- After removing the K-column, the free h² term has coefficient A3+A2*w. -/
theorem last_square_component (A₂ A₃ s w : K) :
    w*(s+A₂)+(A₃+s*w)=A₃+A₂*w := by
  linear_combination (s*w) * (CharTwo.two_eq_zero (R := K))

/-- Normalization at the eleventh row recovers unit linear coefficient. -/
theorem last_coordinate (b l lam h q z : K) (hb : b≠0) :
    (1+lam*l)/b*(b*h) + lam*(h*l + q*h^2)+z = z+h+(lam*q)*h^2 := by
  field_simp
  linear_combination (lam*l*h) * (CharTwo.two_eq_zero (R := K))

noncomputable def lastRow (q c : K) : K[X] := C q*X^2+C 1*X+C c

-- The length statement also applies to the actual affine quotient.
omit [CharP K 2] in
theorem lastRow_length (q c : K) (hq : q≠0) :
    Module.finrank K (K[X] ⧸ Ideal.span {lastRow q c}) = 2 := by
  rw [finrank_quotient_span_eq_natDegree]
  exact Polynomial.natDegree_quadratic hq

theorem lastRow_derivative (q c : K) : (lastRow q c).derivative=1 := by
  simp [lastRow, derivative_mul, derivative_pow, CharTwo.two_eq_zero (R := K)]

theorem lastRow_separable (q c : K) : (lastRow q c).Separable := by
  change IsCoprime _ _
  rw [lastRow_derivative]
  exact isCoprime_one_right

theorem lastRow_conjugate (q c h : K) (hq : q≠0) :
    (lastRow q c).eval (h+q⁻¹)=(lastRow q c).eval h ∧ h+q⁻¹ ≠ h := by
  constructor
  · simp only [lastRow, eval_add, eval_mul, eval_pow, eval_X, eval_C,
      one_mul, CharTwo.add_sq]
    field_simp
    linear_combination (CharTwo.two_eq_zero (R := K))
  · simpa using (inv_ne_zero hq)

#print axioms derivative_square_zero
#print axioms unit_pivot_residue
#print axioms last_square_component
#print axioms last_coordinate
#print axioms lastRow_length
#print axioms lastRow_derivative
#print axioms lastRow_separable
#print axioms lastRow_conjugate
end MF25.VerticalNext
