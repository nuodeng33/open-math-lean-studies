import Mathlib.Tactic
import Mathlib.FieldTheory.RatFunc.Basic

namespace MF25.ReflectionSixth

variable {K : Type*} [Field K]

theorem anisotropic [CharZero K] (d x : K)
    (he : 30 * d ^ 2 - 60 * d * x - 41 * x ^ 2 = 0)
    (hns : ¬ ∃ z : K, z ^ 2 = 2130) : d = 0 ∧ x = 0 := by
  have hsq : (30 * (d - x)) ^ 2 = 2130 * x ^ 2 := by linear_combination 30 * he
  have hx : x = 0 := by
    by_contra hn
    apply hns
    refine ⟨30 * (d - x) / x, ?_⟩
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hn), hsq]
  rw [hx] at he
  have hd : d ^ 2 = 0 := by linear_combination he / 30
  exact ⟨Classical.byContradiction fun h => pow_ne_zero 2 h hd, hx⟩

theorem completed_square (a y n t g m p : K) (ha : 3 * a = 2 * y - n)
    (he : -21 * a ^ 2 - 5 * a * n + 162 * a * t + 10 * a * y + 20 * g - 4 * m +
      45 * n * t - 5 * n * y + 5 * p - 81 * t ^ 2 - 90 * t * y + 5 * y ^ 2 = 0)
    (hg : g = 0) :
    (486 * t + 27 * n - 54 * y) ^ 2 = (27 * n - 54 * y) ^ 2 +
      972 * (-12 * m - 2 * n ^ 2 - 7 * n * y + 15 * p + 7 * y ^ 2) := by
  subst g
  linear_combination -2916 * he + 972 * (-21 * a + 2 * n + 162 * t - 4 * y) * ha

open Polynomial

/-- Clearing denominators gives an even degree on the left and an odd one on the right. -/
theorem cleared_not_square (a b : K) (ha : a ≠ 0) (p q : K[X]) (hq : q ≠ 0) :
    p ^ 2 ≠ (C a * X + C b) * q ^ 2 := by
  have hd : (C a * X + C b).natDegree = 1 := by
    rw [natDegree_add_C, natDegree_C_mul_X a ha]
  have hn : C a * X + C b ≠ 0 := by
    intro he
    simp [he] at hd
  intro he
  have h := congrArg natDegree he
  rw [natDegree_mul hn (pow_ne_zero 2 hq), hd, natDegree_pow, natDegree_pow] at h
  omega

theorem linear_not_square (a b : K) (ha : a ≠ 0) :
    ¬ ∃ z : RatFunc K, z ^ 2 = algebraMap K[X] (RatFunc K) (C a * X + C b) := by
  rintro ⟨z, hz⟩
  have hn : algebraMap K[X] (RatFunc K) z.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).mpr z.denom_ne_zero
  apply cleared_not_square a b ha z.num z.denom z.denom_ne_zero
  apply RatFunc.algebraMap_injective K
  rw [map_mul, map_pow, map_pow, ← div_eq_iff (pow_ne_zero 2 hn), ← div_pow, z.num_div_denom]
  exact hz

#print axioms cleared_not_square
#print axioms anisotropic
#print axioms completed_square
#print axioms linear_not_square

end MF25.ReflectionSixth
