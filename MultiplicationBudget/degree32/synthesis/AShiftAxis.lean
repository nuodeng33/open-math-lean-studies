import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Norm.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace MF25.AShiftAxis

/-- Parity excludes both ties regardless of the sign of the right side. -/
theorem order_obstruction {k a g l : ℤ} (hk : Odd k) :
    2*l ≠ 3*k - 2*a ∧ 2*g ≠ 3*k - 2*a := by
  obtain ⟨j, hj⟩ := hk
  omega

variable {K : Type*} [Field K]

/-- The denominator is monic, so any rational square root of 2 gives a
square root in the base field by taking the numerator's leading coefficient. -/
theorem ratFunc_nonsquare (hn : ∀ z : K, z^2 ≠ 2) (z : RatFunc K) : z^2 ≠ 2 := by
  intro hz
  have hd := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero z)
  have he := (div_eq_iff hd).mp (RatFunc.num_div_denom z)
  have hp : z.num^2 = Polynomial.C (2 : K) * z.denom^2 := by
    apply IsFractionRing.injective (Polynomial K) (RatFunc K)
    rw [map_pow, map_mul, map_pow, he, mul_pow, hz, map_ofNat, map_ofNat]
  have hc := congrArg Polynomial.leadingCoeff hp
  apply hn z.num.leadingCoeff
  simpa [Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_mul,
    (RatFunc.monic_denom z).leadingCoeff] using hc

variable {E : Type*} [Field E] [Algebra K E]

/-- Taking norms of a putative square root gives a square root in K after
removing the even part of the extension degree. -/
theorem odd_nonsquare [CharZero K] (hn : ∀ z : K, z^2 ≠ 2)
    (ho : Odd (Module.finrank K E)) (y : E) : y^2 ≠ 2 := by
  intro hy
  obtain ⟨m, hm⟩ := ho
  have he : y^2 = algebraMap K E 2 := by rw [hy, map_ofNat]
  have ht := congrArg (Algebra.norm K) he
  rw [map_pow, Algebra.norm_algebraMap, hm, pow_succ _ (2*m), Nat.mul_comm 2 m, pow_mul _ m,
    mul_comm _ (2 : K)] at ht
  apply hn (Algebra.norm K y / 2^m)
  rw [div_pow, div_eq_iff (pow_ne_zero 2 (pow_ne_zero m (by norm_num : (2 : K) ≠ 0)))]
  exact ht

theorem no_odd_root [CharZero K] (hn : ∀ z : K, z^2 ≠ 2)
    (ho : Odd (Module.finrank K E)) (x : E) : x^2 - x + 1/8 ≠ 0 := by
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  intro hx
  apply odd_nonsquare hn ho (4*x - 2)
  linear_combination 16*hx

#print axioms order_obstruction
#print axioms ratFunc_nonsquare
#print axioms odd_nonsquare
#print axioms no_odd_root

end MF25.AShiftAxis
