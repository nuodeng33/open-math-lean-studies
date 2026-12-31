import DivisorCoverLayer
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith

namespace DivisorCover
open Finset

def leading (a : ℕ → ℚ) (n : ℕ) (x : ℚ) :=
  ∑ j ∈ range (n+1), a j * (-x)⁻¹ ^ j

def budget (a : ℕ → ℚ) (n : ℕ) := ∑ i ∈ range n, |a (i+1)|

theorem cost_nn (a : ℕ → ℚ) (n : ℕ) : 0 ≤ budget a n :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem error_size {x : ℚ} (h : 1 ≤ x) (a : ℕ → ℚ) (n : ℕ) :
    |leading a n x - a 0| ≤ budget a n * x⁻¹ := by
  unfold leading budget
  rw [sum_range_succ', pow_zero, mul_one,add_sub_cancel_right]
  apply (abs_sum_le_sum_abs ..).trans
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_pow,inv_neg,abs_neg,abs_of_pos (inv_pos.mpr (show 0 < x by linarith))]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact le_trans (pow_le_pow_of_le_one (by exact inv_nonneg.mpr (by linarith))
    (inv_le_one_of_one_le₀ h) (Nat.succ_pos i)) (pow_one _).le

theorem leading_pos {a : ℕ → ℚ} {n : ℕ} {x : ℚ}
    (h0 : 1 ≤ a 0) (hx : 1 ≤ x) (hc : budget a n < x) :
    0 < leading a n x := by
  have hp : 0 < x := by linarith
  have hu := (error_size hx a n).trans_lt
    (show budget a n * x⁻¹ < 1 by
      have hh := mul_lt_mul_of_pos_right hc (inv_pos.mpr hp)
      rwa [mul_inv_cancel₀ hp.ne'] at hh)
  linarith only [(abs_lt.mp hu).1,h0]

def revSum (a : ℕ → ℚ) (n : ℕ) (x : ℚ) := ∑ j ∈ range (n+1), a j * (-x)^(n-j)

theorem factor_leading (a : ℕ → ℚ) (n : ℕ) {x : ℚ} (hx : 0 < x) :
    revSum a n x = (-x)^n * leading a n x := by
  unfold revSum leading
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [pow_sub₀ (-x) (neg_ne_zero.mpr hx.ne') (by simpa [Nat.lt_succ_iff] using hj), inv_pow]
  ring

end DivisorCover
