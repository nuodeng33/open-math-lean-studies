module

public import LogRank.BrookDialHalf

/-! Comparing the moving cutoff and the derivative weight with the fixed singular bands. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Real
variable {t T : ℝ} {i j : ℕ}

theorem wave_eq (i : ℕ) (t : ℝ) : wave i t = ((16:ℝ)^i / exp t)^2 := by
  rw [wave,Nat.mul_comm 2 i,pow_mul,div_pow,← Real.exp_natCast_mul,Nat.cast_ofNat,
    neg_mul,Real.exp_neg,div_eq_mul_inv]

theorem wave_scale (i : ℕ) (t : ℝ) : wave i t * (exp t)^2 = ((16:ℝ)^i)^2 := by
  rw [wave_eq,div_pow,div_mul_cancel₀ _ (by positivity)]

theorem wave_small (h : (16:ℝ)^i ≤ exp t) : wave i t ≤ 1 := by
  rw [wave_eq]
  exact pow_le_one₀ (by positivity) ((div_le_one (exp_pos _)).mpr h)

theorem wave_large (h : exp t ≤ (16:ℝ)^i) : 1 ≤ wave i t := by
  rw [wave_eq]
  exact one_le_pow₀ ((one_le_div (exp_pos _)).mpr h)

theorem wave_mono (t : ℝ) (h : i ≤ j) : wave i t ≤ wave j t := by
  unfold wave
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
    (Nat.mul_le_mul_left 2 h)) (exp_pos _).le

theorem b_mono (t : ℝ) (h : i ≤ j) : b i t ≤ b j t := by
  have hp := wave_pos i t
  unfold b
  exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (add_le_add_right (wave_mono t h) _)) _

theorem b_large (h : exp t ≤ (16:ℝ)^i) : 1 ≤ b i t := by
  have hp := wave_pos i t
  rw [b_eq,le_div_iff₀ (by positivity)]
  linarith only [wave_large h]

theorem b_wave (i : ℕ) (t : ℝ) : b i t ≤ 2 * wave i t := by
  have hp := wave_pos i t
  rw [b_eq]
  exact div_le_self (by positivity) (le_add_of_nonneg_right hp.le)

theorem b_scale (i : ℕ) (t : ℝ) : b i t * (exp t)^2 ≤ 2 * ((16:ℝ)^i)^2 := by
  rw [← wave_scale i t,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (b_wave _ _) (sq_nonneg _)

theorem W_lower (T : ℝ) (h : (16:ℝ)^i ≤ exp t) : 1/2 ≤ W T i t := by
  have hp := wave_pos i t
  rw [W,le_div_iff₀ (by positivity)]
  linarith only [wave_small h,wave_pos i T]

theorem W_upper (t : ℝ) (h : (16:ℝ)^i ≤ exp T) :
    W T i t * ((16:ℝ)^i)^2 ≤ 2 * (exp t)^2 := by
  have hx := wave_pos i t
  have hu : W T i t * wave i t ≤ 2 := by
    rw [W,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right (wave_small h) hx.le]
  rw [← wave_scale i t,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)

theorem W_scale (t : ℝ) (h : (16:ℝ)^i ≤ exp T) :
    (W T i t)^2 * ((16:ℝ)^i)^2 ≤ 2 * (exp t)^2 * b i t := by
  have hx := wave_pos i t
  have hu : (W T i t)^2 * wave i t ≤ 2 * b i t := by
    rw [W,b_eq]
    field_simp
    have hh : (1 + wave i T)^2 ≤ 2^2 := by
      have := wave_pos i T
      exact pow_le_pow_left₀ (by positivity) (by linarith only [wave_small h]) _
    nlinarith only [hh,hx]
  rw [← wave_scale i t,← mul_assoc,mul_right_comm 2]
  exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)

end LogRank.Square.Fast.Brook
