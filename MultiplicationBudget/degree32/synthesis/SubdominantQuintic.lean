import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

namespace MF25.SubdominantQuintic
open Polynomial

theorem ratfunc_nonsquare {K : Type*} [Field K] (a : K)
    (h : ∀ b : K, b ^ 2 ≠ a) :
    ∀ b : RatFunc K, b ^ 2 ≠ algebraMap K (RatFunc K) a := by
  intro b hb
  have hmap : algebraMap K (RatFunc K) a = algebraMap K[X] (RatFunc K) (C a) := by
    rfl
  have hpoly := RatFunc.num_denom_mul b b
  rw [← sq, hb, hmap] at hpoly
  simp only [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, mul_one] at hpoly
  have hl := congrArg Polynomial.leadingCoeff hpoly
  simp only [leadingCoeff_mul, leadingCoeff_C, (RatFunc.monic_denom b).leadingCoeff,
    mul_one] at hl
  exact h b.num.leadingCoeff (by simpa [pow_two] using hl.symm)

theorem quadratic_residue_degree {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (a : K) (h : ∀ b : K, b ^ 2 ≠ a)
    (z : L) (hz : z ^ 2 = algebraMap K L a) : 2 ∣ Module.finrank K L := by
  let p : K[X] := X ^ 2 - C a
  have hd : p.natDegree = 2 := natDegree_X_pow_sub_C
  have irr : Irreducible p := X_pow_sub_C_irreducible_of_prime Nat.prime_two h
  have hp : p = minpoly K z := minpoly.eq_of_irreducible_of_monic irr
    (by simpa [p,sub_eq_zero] using hz) (monic_X_pow_sub_C a (by decide : (2:ℕ) ≠ 0))
  rw [← hd, hp]
  exact minpoly.degree_dvd (.of_finite K z)

theorem nonsquare_455 (b : ℚ) : b^2 ≠ 455 := by
  intro h
  have hs : IsSquare ((455:ℕ) : ℚ) := ⟨b, by simpa [pow_two] using h.symm⟩
  obtain ⟨n, hn⟩ := Rat.isSquare_natCast_iff.mp hs
  by_cases hn21 : n ≤ 21
  · nlinarith [Nat.mul_self_le_mul_self hn21]
  · have hn22 : 22 ≤ n := by omega
    nlinarith [Nat.mul_self_le_mul_self hn22]

theorem exceptional_degree {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]
    [Algebra K L] [FiniteDimensional K L]
    (h : ∀ b : K, b^2 ≠ 455) (w : L) (hw : 1280*w^2 = 91) :
    2 ∣ Module.finrank K L := by
  apply quadratic_residue_degree (455:K) h (80*w)
  rw [map_ofNat]
  linear_combination 5 * hw

/-- The ninth and seventh homogeneous forms have no projective common zero
in the vanishing half-difference chart. -/
theorem zero_angle {K : Type*} [Field K] [CharZero K] (v t : K)
    (h₉ : 29487634841600*v^2 - 33906768193*t^2 = 0)
    (h₇ : 250644896153600*v^2 + 620152118211*t^2 = 0) :
    v = 0 ∧ t = 0 := by
  have ht : t^2 = 0 := by
    linear_combination (-250644896153600 /
      (250644896153600*33906768193+29487634841600*620152118211) : K)*h₉ +
      (29487634841600 /
      (250644896153600*33906768193+29487634841600*620152118211) : K)*h₇
  have hv : v^2 = 0 := by rw [ht] at h₉; linear_combination (1/29487634841600:K)*h₉
  exact ⟨pow_eq_zero hv, pow_eq_zero ht⟩

#print axioms zero_angle

#print axioms ratfunc_nonsquare
#print axioms exceptional_degree
#print axioms nonsquare_455
end MF25.SubdominantQuintic
