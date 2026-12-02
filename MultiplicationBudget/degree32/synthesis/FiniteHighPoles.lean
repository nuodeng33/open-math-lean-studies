import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace MF25.FiniteHighPoles
open Polynomial

/-- Each independent target coordinate occurs to the first power in a
    residual discriminant. A nonzero affine polynomial cannot be a rational square. -/
theorem affine_not_square {K : Type*} [Field K] (s c : K) (hs : s ≠ 0)
    (w : RatFunc K) : w^2 ≠ RatFunc.C s * RatFunc.X + RatFunc.C c := by
  intro eqn
  let F : K[X] := Polynomial.C s * Polynomial.X + Polynomial.C c
  have hd : F.natDegree = 1 := by
    simp [F, Polynomial.natDegree_C_mul_X _ hs]
  have hn : F ≠ 0 := by
    intro h
    simp [h] at hd
  have denom := RatFunc.algebraMap_ne_zero w.denom_ne_zero
  have e : w.num^2 = F * w.denom^2 := by
    apply RatFunc.algebraMap_injective K
    rw [map_pow, map_mul, map_pow, show algebraMap K[X] (RatFunc K) F =
      RatFunc.C s * RatFunc.X + RatFunc.C c by simp [F], ← eqn]
    conv_rhs => enter [1,1]; rw [← w.num_div_denom]
    field_simp
  have de := congrArg Polynomial.natDegree e
  rw [Polynomial.natDegree_mul hn (pow_ne_zero _ w.denom_ne_zero),
      Polynomial.natDegree_pow, Polynomial.natDegree_pow, hd] at de
  omega
/-- Applied over the field of the other targets after adjoining an
    algebraic point of the high-coordinate centre. -/
theorem residual_quadratic_no_root {K : Type*} [Field K] [CharZero K]
    (a b c s : K) (ha : a ≠ 0) (hs : s ≠ 0) (w : RatFunc K) :
    RatFunc.C a * w^2 + RatFunc.C b * w + RatFunc.C c +
      RatFunc.C s * RatFunc.X ≠ 0 := by
  intro h
  have n : -4*a*s ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ha) hs
  apply affine_not_square (-4*a*s) (b^2-4*a*c) n (2*RatFunc.C a*w+RatFunc.C b)
  simp only [map_mul, map_neg, map_sub, map_pow, map_ofNat]
  linear_combination (4*RatFunc.C a)*h

/-- The two low columns used before the last residue step separate two
    possible poles for every nonzero B. -/
theorem low_columns {K : Type*} [Field K] (B p r : K) (hB : B ≠ 0)
    (h6 : p+r=0) (h3 : B*p=0) : p=0 ∧ r=0 := by
  have hp := (mul_eq_zero.mp h3).resolve_left hB
  exact ⟨hp,by simpa [hp] using h6⟩

#print axioms affine_not_square
#print axioms residual_quadratic_no_root
#print axioms low_columns
end MF25.FiniteHighPoles
