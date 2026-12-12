import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

namespace MF25.ReflectionSecondLabel

open Polynomial
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K]

theorem swap_constant (A : K[X]) : Bivariate.swap (C A) = A.map C := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.map_add]
  | monomial n a =>
    change Bivariate.swap (monomial 0 (monomial n a)) = _
    rw [Bivariate.swap_monomial_monomial]
    simp

/-- Before swapping, the coefficient of the linear term is a unit. -/
theorem linear_irreducible (A : K[X]) (b : K) (hb : b ≠ 0) :
    Irreducible (C A + C (C b) * Y : K[X][Y]) := by
  have hp : (C A + C (C b) * Y : K[X][Y]).IsPrimitive := by
    intro r hr
    have hc := (C_dvd_iff_dvd_coeff _ _).mp hr 1
    have hd : r ∣ C b := by simpa using hc
    exact isUnit_of_dvd_unit hd (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb))
  apply hp.irreducible_of_irreducible_map_of_injective
    (IsFractionRing.injective K[X] (RatFunc K))
  have hu : algebraMap K[X] (RatFunc K) (C b) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (C_ne_zero.mpr hb)
  rw [Polynomial.map_add, Polynomial.map_mul, map_X, map_C, map_C]
  apply irreducible_of_degree_eq_one
  rw [degree_add_eq_right_of_degree_lt, degree_C_mul_X hu]
  rw [degree_C_mul_X hu]
  exact lt_of_le_of_lt degree_C_le zero_lt_one

/-- After the swap the quadratic coefficient is a unit, so Gauss's lemma
transfers irreducibility to K(T)[X]. -/
theorem label_irreducible (A : K[X]) (b : K) (ha : A.natDegree = 2) (hb : b ≠ 0) :
    Irreducible (A.map (algebraMap K (RatFunc K)) +
      C (algebraMap K (RatFunc K) b * RatFunc.X)) := by
  classical
  have hi := (MulEquiv.irreducible_iff Bivariate.swap).mpr (linear_irreducible A b hb)
  rw [map_add, swap_constant, map_mul, swap_constant, Bivariate.swap_Y, map_C, ← map_mul] at hi
  have hp : (A.map C + C (C b * X) : K[X][Y]).IsPrimitive := by
    intro r hr
    have hc := (C_dvd_iff_dvd_coeff _ _).mp hr 2
    have hd : r ∣ C (A.coeff 2) := by simpa [coeff_map] using hc
    have hn : A.coeff 2 ≠ 0 := by
      rw [← ha, ← leadingCoeff, leadingCoeff_ne_zero]
      exact fun h => by simp [h] at ha
    exact isUnit_of_dvd_unit hd (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hn))
  have ht := (hp.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)).mp hi
  rw [Polynomial.map_add, map_C, map_mul, RatFunc.algebraMap_X, Polynomial.map_map] at ht
  exact ht

theorem label_degree (A : K[X]) (b : K) (ha : A.natDegree = 2) :
    (A.map (algebraMap K (RatFunc K)) +
      C (algebraMap K (RatFunc K) b * RatFunc.X)).natDegree = 2 := by
  rw [natDegree_add_C, natDegree_map_eq_of_injective (algebraMap K (RatFunc K)).injective, ha]

open IntermediateField

theorem quadratic_no_odd_root {E : Type*} [Field E] [Algebra K E] [FiniteDimensional K E]
    {p : K[X]} (hi : Irreducible p) (hd : p.natDegree = 2)
    (ho : Odd (Module.finrank K E)) (x : E) : aeval x p ≠ 0 := by
  intro hx
  have hm := minpoly.irreducible (IsIntegral.of_finite K x)
  have hf := minpoly.dvd K x hx
  have he : (minpoly K x).natDegree = p.natDegree :=
    le_antisymm (natDegree_le_of_dvd hf hi.ne_zero)
      (natDegree_le_of_dvd (hm.dvd_symm hi hf) hm.ne_zero)
  have ht := Module.finrank_mul_finrank K K⟮x⟯ E
  rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite K x), he, hd] at ht
  obtain ⟨k, hk⟩ := ho
  omega

theorem label_no_odd_root {E : Type*} [Field E] [Algebra (RatFunc K) E]
    [FiniteDimensional (RatFunc K) E] (A : K[X]) (b : K)
    (ha : A.natDegree = 2) (hb : b ≠ 0)
    (ho : Odd (Module.finrank (RatFunc K) E)) (x : E) :
    aeval x (A.map (algebraMap K (RatFunc K)) +
      C (algebraMap K (RatFunc K) b * RatFunc.X)) ≠ 0 :=
  quadratic_no_odd_root (label_irreducible A b ha hb) (label_degree A b ha) ho x

#print axioms swap_constant
#print axioms linear_irreducible
#print axioms label_irreducible
#print axioms label_degree
#print axioms quadratic_no_odd_root
#print axioms label_no_odd_root

end MF25.ReflectionSecondLabel
