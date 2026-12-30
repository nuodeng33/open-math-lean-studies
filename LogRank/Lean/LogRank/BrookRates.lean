module

public import LogRank.BrookRatesCompare
public import LogRank.BrookRatesTime
public import LogRank.BrookPeak

/-! The cutoff estimates in the normalizations used for reversal and recovery. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Real
variable {T t H Q : ℝ} {i j : ℕ}

theorem b_source (i : ℕ) (t : ℝ) :
    √(b i t) / (16:ℝ)^i ≤ 2 / exp t := by
  rw [div_le_div_iff₀ (by positivity) (exp_pos _)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (b_pos _ _).le]
  exact (b_scale i t).trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

theorem W_target (t : ℝ) (h : (16:ℝ)^i ≤ exp T) :
    W T i t / √(b i t) * 16^i ≤ 2 * exp t := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (Real.sqrt_pos.mpr (b_pos i t))]
  have hp := b_pos i t
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hp.le]
  exact (W_scale t h).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) hp.le)

theorem WV_lower (T : ℝ) (h : i ≤ j) : 1/4 ≤ W T i (bandTime j) * V i (bandTime j) := by
  have h₁ := W_at_band T h
  have h₂ := V_lower i (bandTime j)
  exact (show (1:ℝ)/4 = 1/2 * (1/2) by norm_num).trans_le
    (mul_le_mul h₁ h₂ (by norm_num) (W_pos _ _ _).le)

theorem peak_recover (i : ℕ) (hH : 0 ≤ H) (hx : q (bandTime i) * H ≤ 4*Q) :
    H ≤ ((16:ℝ)^i)^2 * (4*Q) := by
  apply (le_mul_of_one_le_left hH (q_band i)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)

end LogRank.Square.Fast.Brook
