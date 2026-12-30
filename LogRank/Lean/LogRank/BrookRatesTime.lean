module

public import LogRank.BrookRatesScale
public import LogRank.BrookPeakRight

/-! The time of the last singular band and the scalar recovery weights. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Real
variable {t η ξ : ℝ} {i j : ℕ}

def bandTime (j : ℕ) := (j : ℝ) * log 16

theorem bandTime_nonneg (j : ℕ) : 0 ≤ bandTime j :=
  mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))

theorem exp_bandTime (j : ℕ) : exp (bandTime j) = (16:ℝ)^j := by
  rw [bandTime,Real.exp_natCast_mul,Real.exp_log (by norm_num)]

theorem bandTime_mono (h : i ≤ j) : bandTime i ≤ bandTime j :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (log_nonneg (by norm_num))

theorem band_le_exp (h : i ≤ j) : (16:ℝ)^i ≤ exp (bandTime j) := by
  rw [exp_bandTime]
  exact pow_le_pow_right₀ (by norm_num) h

theorem W_at_band (T : ℝ) (h : i ≤ j) : 1/2 ≤ W T i (bandTime j) :=
  W_lower T (band_le_exp h)

theorem W_scale_band (t : ℝ) (h : i ≤ j) :
    (W (bandTime j) i t)^2 * ((16:ℝ)^i)^2 ≤ 2 * (exp t)^2 * b i t :=
  W_scale t (band_le_exp h)

theorem b_last (h : t ≤ bandTime j) : 1 ≤ b j t :=
  b_large ((exp_le_exp.mpr h).trans_eq (exp_bandTime _))

theorem q_recover (ht : 0 ≤ t) : 1 ≤ (exp t)^2 * q t := by
  rw [q,← Real.exp_natCast_mul,← Real.exp_add]
  exact Real.one_le_exp_iff.mpr (by push_cast; linarith only [ht])

theorem q_band (i : ℕ) : 1 ≤ ((16:ℝ)^i)^2 * q (bandTime i) := by
  simpa only [exp_bandTime] using q_recover (bandTime_nonneg i)

theorem q_weight (ht : 0 ≤ t) : q t ^ 128 * exp t ^ 255 ≤ 1 := by
  rw [q,← Real.exp_natCast_mul,← Real.exp_natCast_mul,← Real.exp_add]
  exact Real.exp_le_one_iff.mpr (by push_cast; linarith only [ht])

theorem q_observation (ht : 0 ≤ t) (he : 0 < η) (hx : 0 ≤ ξ)
    (hb : η^255 ≤ ξ^128) : 1 ≤ ξ / q t ∨ (exp t * η)^2 ≤ ξ / q t := by
  have hp := q_pos t
  have hs := q_weight ht
  rcases le_total 1 (exp t * η) with h|h
  · left
    rw [le_div_iff₀ hp,one_mul]
    apply le_of_pow_le_pow_left₀ (by decide : 128 ≠ 0) hx
    have hu := one_le_pow₀ h (n := 255)
    rw [mul_pow] at hu
    apply (le_mul_of_one_le_right (by positivity : 0 ≤ q t ^ 128) hu).trans
    rw [← mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) hs).trans hb
  right
  rw [le_div_iff₀ hp]
  apply le_of_pow_le_pow_left₀ (by decide : 128 ≠ 0) hx
  rw [mul_pow,← pow_mul,show 2*128=255+1 by decide,pow_succ,mul_pow (exp t) η]
  calc
    _ = (q t ^ 128 * exp t ^ 255) * (exp t * η) * η^255 := by ring
    _ ≤ η^255 := mul_le_of_le_one_left (by positivity)
      ((mul_le_of_le_one_left (by positivity) hs).trans h)
    _ ≤ _ := hb

end LogRank.Square.Fast.Brook
