import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.FieldTheory.RatFunc.AsPolynomial

namespace MF25.ReflectionOcticGenericLabel

open Polynomial
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K]

/-- Any common divisor of the two coefficients divides the nonzero
constant A(0), since X divides A - C (A(0)). -/
theorem linear_primitive (A : K[X]) (ha : A.eval 0 ≠ 0) :
    (C A + C X * Y : K[X][Y]).IsPrimitive := by
  intro r hr
  have hc := (C_dvd_iff_dvd_coeff _ _).mp hr
  have h₀ : r ∣ A := by simpa using hc 0
  have h₁ : r ∣ X := by simpa using hc 1
  have hd : X ∣ A - C (A.eval 0) := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    simp
  have h : r ∣ C (A.eval 0) := by
    simpa using dvd_sub h₀ (h₁.trans hd)
  exact isUnit_of_dvd_unit h (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha))

theorem linear_irreducible (A : K[X]) (ha : A.eval 0 ≠ 0) :
    Irreducible (C A + C X * Y : K[X][Y]) := by
  apply (linear_primitive A ha).irreducible_of_irreducible_map_of_injective
    (IsFractionRing.injective K[X] (RatFunc K))
  rw [Polynomial.map_add, Polynomial.map_mul, map_X, map_C, map_C, RatFunc.algebraMap_X]
  apply irreducible_of_degree_eq_one
  rw [degree_add_eq_right_of_degree_lt, degree_C_mul_X RatFunc.X_ne_zero]
  rw [degree_C_mul_X RatFunc.X_ne_zero]
  exact lt_of_le_of_lt degree_C_le zero_lt_one

theorem swap_constant (A : K[X]) : Bivariate.swap (C A) = A.map C := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.map_add]
  | monomial n a =>
    change Bivariate.swap (monomial 0 (monomial n a)) = _
    rw [Bivariate.swap_monomial_monomial]
    simp

theorem swapped_irreducible (A : K[X]) (ha : A.eval 0 ≠ 0) :
    Irreducible (A.map C + C X * Y : K[X][Y]) := by
  have hs := (MulEquiv.irreducible_iff Bivariate.swap).mpr (linear_irreducible A ha)
  rw [map_add, swap_constant, map_mul, Bivariate.swap_X, Bivariate.swap_Y, mul_comm] at hs
  exact hs

/-- Over the rational function field, A(X) + Z*X is irreducible.
Its nonzero constant coefficient suffices, without a degree bound. -/
theorem generic_label (A : K[X]) (ha : A.eval 0 ≠ 0) :
    Irreducible (A.map (algebraMap K (RatFunc K)) + C RatFunc.X * X) := by
  classical
  have hp : (A.map C + C X * Y : K[X][Y]).IsPrimitive := by
    intro r hr
    have hc := (C_dvd_iff_dvd_coeff _ _).mp hr 0
    have hd : r ∣ C (A.eval 0) := by simpa [coeff_zero_eq_eval_zero] using hc
    exact isUnit_of_dvd_unit hd (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha))
  have hi := (hp.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)).mp
    (swapped_irreducible A ha)
  rw [Polynomial.map_add, Polynomial.map_mul, map_X, map_C, RatFunc.algebraMap_X,
    Polynomial.map_map] at hi
  exact hi

#print axioms linear_primitive
#print axioms linear_irreducible
#print axioms swap_constant
#print axioms swapped_irreducible
#print axioms generic_label

end MF25.ReflectionOcticGenericLabel
