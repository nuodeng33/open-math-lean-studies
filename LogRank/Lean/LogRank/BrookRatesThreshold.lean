module

public import LogRank.BrookRates

/-! A small slow weight separates the output from every rapidly moving input. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Real
variable {i j d : ℕ} {A t : ℝ}

theorem slow_power (i : ℕ) (t : ℝ) : slow i t ^ 128 = wave i t := by
  rw [slow,← Real.rpow_mul_natCast (wave_pos i t).le,
    show theta * ((128:ℕ):ℝ) = 1 by norm_num [theta],Real.rpow_one]

theorem g_threshold (hA : 1 ≤ A) (h : g i t < 1/(1024*A)) :
    (32*A^16)^2 * wave i t ≤ 1 := by
  have ha := zero_lt_one.trans_le hA
  have hb : b i t < 1 := (b_le_g i t).trans_lt
    (h.trans_le ((div_le_one (by positivity)).mpr (by linarith only [hA])))
  have hs := slow_g (wave_small (lt_of_not_ge (fun h => hb.not_ge (b_large h))).le)
  have hp := slow_pos i t
  have hc : 2*A*slow i t ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at h
    linarith only [h,mul_le_mul_of_nonneg_left hs ha.le]
  have hd : (32*A^16)^2 ≤ (2*A)^128 := by
    rw [mul_pow,mul_pow,← pow_mul]
    exact mul_le_mul (by norm_num)
      (pow_le_pow_right₀ hA (by decide)) (by positivity) (by positivity)
  apply (mul_le_mul_of_nonneg_right hd (wave_pos i t).le).trans
  rw [← slow_power,← mul_pow]
  exact pow_le_one₀ (by positivity) hc

theorem g_threshold_scale (hA : 1 ≤ A) (h : g i t < 1/(1024*A)) :
    (16:ℝ)^i ≤ exp t / (32*A^16) := by
  have ha := zero_lt_one.trans_le hA
  rw [le_div_iff₀ (by positivity),mul_comm]
  apply le_of_sq_le_sq _ (exp_pos t).le
  rw [mul_pow,← wave_scale i t,← mul_assoc]
  exact mul_le_of_le_one_left (sq_nonneg _) (g_threshold hA h)

theorem g_threshold_zero (hA : 1 ≤ A) (hd : (d:ℝ) ≤ A^16)
    (h : g i t < 1/(1024*A)) : b 0 t * d ≤ 1 := by
  have hh : 2*(d:ℝ) ≤ (32*A^16)^2 := by
    have ha := one_le_pow₀ (n := 16) hA
    nlinarith only [hd,ha,one_le_pow₀ (n := 2) ha]
  apply le_trans _ (g_threshold hA h)
  apply (mul_le_mul_of_nonneg_right
    ((b_mono t (Nat.zero_le i)).trans (b_wave i t)) (Nat.cast_nonneg d)).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hh (wave_pos i t).le

theorem g_threshold_last (hA : 1 ≤ A) (ht : t ≤ bandTime j) :
    ¬ g j t < 1/(1024*A) := by
  have ha := zero_lt_one.trans_le hA
  exact not_lt_of_ge (((div_le_one (by positivity)).mpr
    (by linarith only [hA])).trans ((b_last ht).trans (b_le_g _ _)))

end LogRank.Square.Fast.Brook
