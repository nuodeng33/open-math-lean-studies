module

public import LogRank.PulseCost

/-! Changing back to the original test cancels the auxiliary width. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Pulse

open Finset Real Matrix Jet Moment
open scoped Classical
variable {K g d e r t u m : ℕ}

variable {a : ℝ}

theorem threshold (hk : 16 ≤ (K:ℝ)) (hm : 0 < m) (ha : 0 < a) (ht : 0 < t)
    (h₁ : t^30 ≤ K) (h₂ : (t:ℝ)^d ≤ K * (2 * √(m:ℝ) / a)) :
    a^2/(K:ℝ)^4 ≤ (m:ℝ) * (((t:ℝ)^(2*d+30))⁻¹ / 2) := by
  have hk' : 0 < (K:ℝ) := by linarith only [hk]
  have h₁' : (t:ℝ)^30 ≤ (K:ℝ) := by
    rw [← Nat.cast_pow]
    exact Nat.cast_le.mpr h₁
  have hh : (t:ℝ)^(2*d+30) ≤ (K * (2 * √(m:ℝ) / a))^2 * K := by
    rw [pow_add, mul_comm 2 d, pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h₂ 2) h₁' (by positivity) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    ((inv_le_inv₀ (by positivity) (by positivity)).mpr hh) (by norm_num : (0:ℝ) ≤ 2))
    (Nat.cast_nonneg m))
  rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  field_simp
  linarith only [hk]

theorem threshold_eight (hk : 16 ≤ (K:ℝ)) (hm : 0 < m) (ha : 0 < a) (ht : 0 < t)
    (h₁ : t^30 ≤ K) (h₂ : (t:ℝ)^d ≤ K * (2 * √(m:ℝ) / a)) :
    a^2/(K:ℝ)^8 ≤ (m:ℝ) * (((t:ℝ)^(2*d+30))⁻¹ / 2) := by
  have hk' : 0 < (K:ℝ) := by linarith only [hk]
  exact (div_le_div_of_nonneg_left (sq_nonneg a) (by positivity)
    (pow_le_pow_right₀ (by linarith only [hk] : 1 ≤ (K:ℝ)) (by decide : 4 ≤ 8))).trans
    (threshold hk hm ha ht h₁ h₂)

end LogRank.Pulse
