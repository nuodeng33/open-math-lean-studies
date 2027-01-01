import TateRackWeight

namespace TateRack

open Finset

theorem total_moment (n : ℕ) (t : ℝ) :
    (1+t^2) * ∑ k ∈ range (n+1), k * mass n t k =
      n * t^2 * (1+t^2)^n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    simp only [shifted, Nat.cast_zero, zero_mul, add_zero]
    rw [← mul_sum, binomial, pow_succ]
    ring

theorem cap_moment (q : ℕ) (t : ℝ) :
    ∑ k ∈ range (q-2+1), k * mass (q-2) t k ≤
      q * t^2 * (1+t^2)^(q-2) := by
  have hs : 0 ≤ ∑ k ∈ range (q-2+1), k * mass (q-2) t k :=
    sum_nonneg fun k _ => mul_nonneg (by positivity) (positive_mass _ _ _)
  apply le_trans (le_mul_of_one_le_left hs (le_add_of_nonneg_right (sq_nonneg t)))
  rw [total_moment]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le q 2)) (sq_nonneg t)) (by positivity)

end TateRack
