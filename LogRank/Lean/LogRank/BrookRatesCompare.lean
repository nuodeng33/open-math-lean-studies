module

public import LogRank.BrookRatesScale

/-! Compare different spectral bands by the wider occupation weight. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Real
variable {i j : ℕ} {t K : ℝ}

theorem b_slow (i : ℕ) (t : ℝ) : b i t ≤ 2 * slow i t := by
  rcases le_total (wave i t) 1 with h|h
  · apply (b_wave i t).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have he := Real.rpow_le_rpow_of_exponent_ge (wave_pos i t) h
      (show theta ≤ 1 by norm_num [theta])
    rwa [Real.rpow_one] at he
  exact (b_le i t).trans (le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow h theta_pos.le))

theorem slow_g (h : wave i t ≤ 1) : slow i t ≤ 384 * g i t := by
  have hx := slow_pos i t
  have hy : slow i t ≤ 1 := Real.rpow_le_one (wave_pos _ _).le h theta_pos.le
  have ha : (1 + slow i t) * (2 + slow i t) ≤ 6 := by
    exact (mul_le_mul (show 1+slow i t ≤ 2 by linarith only [hy])
      (show 2+slow i t ≤ 3 by linarith only [hy]) (by positivity)
      (by norm_num)).trans_eq (by norm_num)
  have hb : slow i t ≤ 384 * v i t := by
    rw [v,theta]
    field_simp
    linarith only [ha]
  unfold g
  linarith only [hb,b_pos i t]

theorem slow_ratio (i j : ℕ) (t : ℝ) :
    slow i t = slow j t * ((16:ℝ)^i / 16^j)^(1/64:ℝ) := by
  have he : wave i t = wave j t * ((16:ℝ)^i / 16^j)^2 := by
    rw [wave_eq,wave_eq,← mul_pow]
    field_simp
  rw [slow,he,Real.mul_rpow (wave_pos j t).le (sq_nonneg _),
    ← Real.rpow_natCast_mul (by positivity),slow,theta,Nat.cast_ofNat]
  norm_num

theorem b_le_g_ratio (hK : 1 ≤ K) (h : (16:ℝ)^i ≤ K * 16^j) (t : ℝ) :
    b i t ≤ 1024 * g j t * K^(1/64:ℝ) := by
  have hk : 1 ≤ K^(1/64:ℝ) := Real.one_le_rpow hK (by norm_num)
  rcases le_total (wave j t) 1 with hj|hj
  · apply (b_slow i t).trans
    rw [slow_ratio i j t,← mul_assoc]
    have ht := Real.rpow_le_rpow (by positivity)
      ((div_le_iff₀ (by positivity : (0:ℝ) < 16^j)).mpr h) (by norm_num : 0 ≤ (1/64:ℝ))
    exact mul_le_mul (by linarith only [slow_g hj,g_pos j t]) ht
      (by positivity) (by have := g_pos j t; positivity)
  have hb : 1 ≤ b j t := by
    have := wave_pos j t
    rw [b_eq,le_div_iff₀ (by positivity)]
    linarith only [hj]
  exact (b_le i t).trans ((show 2 ≤ 1024 * g j t by
    linarith only [hb,b_le_g j t]).trans (le_mul_of_one_le_right
      (by have := g_pos j t; positivity) hk))

theorem b_le_g_lag (t : ℝ) (h : j ≤ i) :
    b i t ≤ 1024 * g j t * ((16:ℝ)^i / 16^j)^(1/64:ℝ) :=
  b_le_g_ratio ((one_le_div (by positivity)).mpr
    (pow_le_pow_right₀ (by norm_num) h)) (by rw [div_mul_cancel₀ _ (by positivity)]) t

end LogRank.Square.Fast.Brook
