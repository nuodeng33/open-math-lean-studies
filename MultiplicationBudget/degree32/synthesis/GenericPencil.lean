import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Tactic

namespace MF25.GenericPencil
open Polynomial
open scoped Polynomial.Bivariate
variable {K : Type*} [Field K]
noncomputable section

/-- Before switching the two variables, the generic level equation has
degree one over the function field in the angle. -/
theorem linear_level {f g : K[X]} (cop : IsCoprime f g) (hg : g ≠ 0) :
    Irreducible (C g * Y + C f) := by
  classical
  letI := Classical.arbitrary (NormalizedGCDMonoid K[X])
  have prim : (C g * Y + C f).IsPrimitive := by
    intro r hr
    have hc := (C_dvd_iff_dvd_coeff _ _).mp hr
    apply cop.isUnit_of_dvd'
    · simpa using hc 0
    · simpa using hc 1
  apply (prim.irreducible_iff_irreducible_map_fraction_map (K:=RatFunc K)).mpr
  apply Polynomial.irreducible_of_degree_eq_one
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X]
  have ng : algebraMap K[X] (RatFunc K) g ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg
  rw [degree_add_eq_left_of_degree_lt,degree_C_mul_X ng]
  exact lt_of_le_of_lt degree_C_le (by rw [degree_C_mul_X ng]; decide)

/-- Over the independent target parameter the same curve is irreducible in
the angle. The degree guard discards only a constant angle equation. -/
theorem generic_level {f g : K[X]} (cop : IsCoprime f g) (hg : g ≠ 0)
    (hd : (Bivariate.swap (C g * Y + C f)).natDegree ≠ 0) :
    Irreducible ((Bivariate.swap (C g * Y + C f)).map (algebraMap K[X] (RatFunc K))) := by
  classical
  letI := Classical.arbitrary (NormalizedGCDMonoid K[X])
  have hi := (MulEquiv.irreducible_iff (Bivariate.swap (R:=K))).mpr (linear_level cop hg)
  exact ((hi.isPrimitive hd).irreducible_iff_irreducible_map_fraction_map).mp hi

private theorem swap_const (f : K[X]) :
    Bivariate.swap (C f) = f.map (C : K →+* K[X]) := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add,Polynomial.map_add,ha,hb]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp [map_mul]

/-- The exact pole profile (3,4) used on the octic chart: the level
polynomial in the angle is irreducible over the independent target. -/
theorem seven_level {f : K[X]} (h0 : f.coeff 0 ≠ 0) (h7 : f.natDegree = 7) :
    Irreducible ((f.map (C : K →+* K[X]) + C X * Y^3).map
      (algebraMap K[X] (RatFunc K))) := by
  classical
  have cp := ((irreducible_X (R:=K)).isCoprime_or_dvd f).resolve_right
    (by simpa [Polynomial.X_dvd_iff] using h0)
  have hswap : Bivariate.swap (C (X^3 : K[X]) * Y + C f) =
      f.map (C : K →+* K[X]) + C X * Y^3 := by
    rw [map_add,map_mul,swap_const,Bivariate.swap_Y,swap_const]
    simp only [Polynomial.map_pow,Polynomial.map_X]
    ring
  have nd : (f.map (C : K →+* K[X])).natDegree = 7 := by
    rw [natDegree_map_eq_of_injective C_injective,h7]
  have nd₂ : ((C X : K[X][Y]) * Y^3).natDegree = 3 := by
    rw [natDegree_C_mul (by exact X_ne_zero),natDegree_pow,natDegree_X,mul_one]
  have pos : (Bivariate.swap (C (X^3 : K[X]) * Y + C f)).natDegree ≠ 0 := by
    rw [hswap,natDegree_add_eq_left_of_natDegree_lt (by omega)]
    omega
  rw [← hswap]
  exact generic_level cp.symm.pow_right (pow_ne_zero _ X_ne_zero) pos

#print axioms linear_level
#print axioms generic_level
#print axioms seven_level
end
end MF25.GenericPencil
