module

public import LogRank.BrookRates

/-! A fixed exponential profile compatible with Brook's original speed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Thermo

open Real Square.Fast.Brook

theorem rate_one (i : ℕ) (t : ℝ) :
    exp (-(max (t - bandTime i) 0) / 4) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith only [le_max_right (t - bandTime i) (0:ℝ)])

theorem rate_wave (i : ℕ) {t : ℝ} (ht : bandTime i ≤ t) :
    exp (-(max (t - bandTime i) 0) / 4) ^ 8 = wave i t := by
  rw [max_eq_left (sub_nonneg.mpr ht),wave_eq,← exp_bandTime,← Real.exp_sub,
    ← Real.exp_natCast_mul,← Real.exp_natCast_mul]
  push_cast
  congr 1
  ring

theorem rate_le (i : ℕ) (t : ℝ) :
    exp (-(max (t - bandTime i) 0) / 4) ≤ 512 * g i t := by
  rcases le_total t (bandTime i) with h|h
  · exact (rate_one i t).trans (by linarith only [b_last h,b_le_g i t])
  have hw := wave_small ((exp_bandTime i).symm.le.trans (exp_le_exp.mpr h))
  have hc : exp (-(max (t - bandTime i) 0) / 4) = wave i t ^ (1/8:ℝ) := by
    rw [← rate_wave i h,← Real.rpow_natCast_mul (exp_pos _).le]
    norm_num
  rw [hc]
  apply le_trans (b := slow i t)
  · exact Real.rpow_le_rpow_of_exponent_ge (wave_pos i t) hw (by norm_num [theta])
  linarith only [slow_g hw,g_pos i t]

theorem b_rate (i : ℕ) (t : ℝ) :
    b i t ≤ 2 * exp (-(max (t - bandTime i) 0) / 4)^2 := by
  rcases le_total t (bandTime i) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),neg_zero,zero_div,exp_zero,one_pow,mul_one]
    exact b_le i t
  apply (b_wave i t).trans
  rw [← rate_wave i h]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (exp_pos _).le (rate_one i t) (by decide)) (by norm_num)

theorem b_sq_rate (i : ℕ) (t : ℝ) :
    (b i t)^2 ≤ 2 * exp (-(max (t - bandTime i) 0) / 4)^2 * g i t := by
  rw [sq (b i t)]
  exact mul_le_mul (b_rate i t) (b_le_g i t) (b_pos i t).le (by positivity)

end LogRank.Thermo
