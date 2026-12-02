import GenericPencil

open Polynomial
open scoped Polynomial.Bivariate

namespace MF25.QuarticSexticPencil
variable {K : Type*} [Field K]
noncomputable section

private theorem swap_const (f : K[X]) :
    Bivariate.swap (C f) = f.map (C : K →+* K[X]) := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add,Polynomial.map_add,ha,hb]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp [map_mul]

/-- The level in the independent parameter is irreducible and has angle degree six.
    In the application the equation is rescaled to (X^3 + a)^2 + W*X. -/
theorem sextic_level (a : K) (ha : a ≠ 0) :
    let f : K[X] := (X^3+C a)^2
    let poly := ((f.map (C : K →+* K[X]) + C X * Y).map
        (algebraMap K[X] (RatFunc K)))
    Irreducible poly ∧ poly.natDegree=6 := by
  classical
  dsimp only
  let f : K[X] := (X^3+C a)^2
  change Irreducible ((f.map (C : K →+* K[X])+C X*Y).map _) ∧ _
  have nd0 : (X^3+C a : K[X]).natDegree=3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simp
  have nd : f.natDegree=6 := by simp [f,natDegree_pow,nd0]
  have nonzero : f.coeff 0 ≠ 0 := by simp [f,coeff_zero_eq_eval_zero,ha]
  have cp := ((irreducible_X (R:=K)).isCoprime_or_dvd f).resolve_right
    (by simpa [X_dvd_iff] using nonzero)
  have sw : Bivariate.swap (C (X : K[X]) * Y + C f) =
      f.map (C : K →+* K[X]) + C X * Y := by
    rw [map_add,map_mul,swap_const,Bivariate.swap_Y,swap_const]
    simp only [Polynomial.map_X]
    ring
  have deg1 : ((C X : K[X][Y]) * Y).natDegree=1 := by
    rw [natDegree_C_mul (by exact X_ne_zero),natDegree_X]
  have deg6 : (f.map (C : K →+* K[X])+C X*Y).natDegree=6 := by
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_map_eq_of_injective C_injective,nd]
    rw [deg1,natDegree_map_eq_of_injective C_injective,nd]
    decide
  constructor
  · rw [←sw]
    apply MF25.GenericPencil.generic_level cp.symm X_ne_zero
    rw [sw,deg6]; decide
  · rw [natDegree_map_eq_of_injective (IsFractionRing.injective K[X] (RatFunc K)),deg6]

#print axioms sextic_level
end
end MF25.QuarticSexticPencil
