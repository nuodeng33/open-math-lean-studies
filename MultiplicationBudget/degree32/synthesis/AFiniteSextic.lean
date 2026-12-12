import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

namespace MF25.AFiniteSextic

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

/-- A nonzero constant term excludes the factor X, and scaling X^k by a
nonzero scalar does not introduce common factors. -/
theorem linear_irreducible (A : K[X]) (b : K) (k : ℕ) (ha : A.eval 0 ≠ 0) (hb : b ≠ 0) :
    Irreducible (C A + C (C b * X^k) * Y : K[X][Y]) := by
  have hax : IsCoprime A X := by
    apply IsCoprime.symm
    apply (irreducible_X.isCoprime_or_dvd A).resolve_right
    rwa [X_dvd_iff, coeff_zero_eq_eval_zero]
  have hac : IsCoprime A (C b * X^k) := by
    rw [isCoprime_mul_unit_left_right (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb))]
    exact hax.pow_right
  have hp : (C A + C (C b * X^k) * Y : K[X][Y]).IsPrimitive := by
    intro r hr
    have hc := (C_dvd_iff_dvd_coeff _ _).mp hr
    exact hac.isUnit_of_dvd' (by simpa using hc 0) (by simpa [coeff_zero_eq_eval_zero] using hc 1)
  apply hp.irreducible_of_irreducible_map_of_injective
    (IsFractionRing.injective K[X] (RatFunc K))
  have hu : algebraMap K[X] (RatFunc K) (C b * X^k) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (mul_ne_zero (C_ne_zero.mpr hb) (pow_ne_zero k X_ne_zero))
  rw [Polynomial.map_add, Polynomial.map_mul, map_X, map_C, map_C]
  apply irreducible_of_degree_eq_one
  rw [degree_add_eq_right_of_degree_lt, degree_C_mul_X hu]
  rw [degree_C_mul_X hu]
  exact lt_of_le_of_lt degree_C_le zero_lt_one

/-- After swapping variables the constant term A(0) is a unit, so Gauss's
lemma transfers irreducibility to the rational function field. -/
theorem label_irreducible (A : K[X]) (b : K) {k : ℕ} (hk : 0 < k)
    (ha : A.eval 0 ≠ 0) (hb : b ≠ 0) :
    Irreducible (A.map (algebraMap K (RatFunc K)) +
      C (algebraMap K (RatFunc K) b * RatFunc.X) * X^k) := by
  classical
  have hi := (MulEquiv.irreducible_iff Bivariate.swap).mpr (linear_irreducible A b k ha hb)
  rw [map_add, swap_constant, map_mul, swap_constant, Bivariate.swap_Y, Polynomial.map_mul,
    map_C, Polynomial.map_pow, map_X, mul_right_comm, ← map_mul] at hi
  have hp : (A.map C + C (C b * X) * Y^k : K[X][Y]).IsPrimitive := by
    intro r hr
    have hc := (C_dvd_iff_dvd_coeff _ _).mp hr 0
    have hd : r ∣ C (A.eval 0) := by
      simpa [coeff_zero_eq_eval_zero, zero_pow hk.ne'] using hc
    exact isUnit_of_dvd_unit hd (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha))
  have ht := (hp.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)).mp hi
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, map_mul,
    RatFunc.algebraMap_X, Polynomial.map_map] at ht
  exact ht

theorem sextic_degree (A : K[X]) (b : K) (ha : A.natDegree = 6) :
    (A.map (algebraMap K (RatFunc K)) +
      C (algebraMap K (RatFunc K) b * RatFunc.X) * X^3).natDegree = 6 := by
  have hd := natDegree_map_eq_of_injective (algebraMap K (RatFunc K)).injective A
  rw [natDegree_add_eq_left_of_natDegree_lt, hd, ha]
  apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
  rw [natDegree_X_pow, hd, ha]
  decide

open IntermediateField

theorem sextic_no_odd_root {E : Type*} [Field E] [Algebra K E] [FiniteDimensional K E]
    {p : K[X]} (hi : Irreducible p) (hd : p.natDegree = 6)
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
    (h₀ : A.eval 0 ≠ 0) (ha : A.natDegree = 6) (hb : b ≠ 0)
    (ho : Odd (Module.finrank (RatFunc K) E)) (x : E) :
    aeval x (A.map (algebraMap K (RatFunc K)) +
      C (algebraMap K (RatFunc K) b * RatFunc.X) * X^3) ≠ 0 :=
  sextic_no_odd_root (label_irreducible A b (by decide : 0 < 3) h₀ hb) (sextic_degree A b ha) ho x

#print axioms swap_constant
#print axioms linear_irreducible
#print axioms label_irreducible
#print axioms sextic_degree
#print axioms sextic_no_odd_root
#print axioms label_no_odd_root

end MF25.AFiniteSextic
