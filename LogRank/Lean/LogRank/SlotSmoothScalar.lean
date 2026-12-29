module

public import LogRank.SlotEntropyBound

/-! The cost of a smooth spectral cutoff compared with the entropy tangent. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotSmooth

open Real StatePick

def coeff (M a b : ℝ) := M * √a / (a+M*b)

variable {M a b e : ℝ}

theorem coeff_eq (hp : 0 < M) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+M*b) * coeff M a b = M * √a := by
  rcases ha.eq_or_lt with h|h
  · simp [← h,coeff]
  exact mul_div_cancel₀ _ (by positivity)

private theorem residual (hp : 0 < M) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (√a - coeff M a b * b)^2 = a * (a/(a+M*b))^2 := by
  rcases ha.eq_or_lt with h|h
  · simp [← h,coeff]
  have he : √a - coeff M a b * b = √a * (a/(a+M*b)) := by
    unfold coeff
    field_simp
    ring
  rw [he,mul_pow,Real.sq_sqrt ha]

theorem scalar (hM : 4 ≤ log M) (hp : 0 < M) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 0 < e) :
    (√a - coeff M a b * b)^2 ≤
      a / M + 4 * (a*log a - a*StatePick.slope (e/M) b + b + e) / log M := by
  have hl : 0 < log M := by linarith only [hM]
  have hmax : (√a - coeff M a b * b)^2 ≤ a := by
    rw [residual hp ha hb]
    apply mul_le_of_le_one_right ha
    exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by linarith [mul_nonneg hp.le hb])
      (by positivity))
  rcases hb.eq_or_lt with hz|hq
  · apply hmax.trans
    rw [← hz,StatePick.slope,ite_eq_left rfl,log_div he.ne' hp.ne']
    apply le_add_of_nonneg_of_le (by positivity)
    rw [le_div_iff₀ hl]
    nlinarith only [scale_log ha he,ha,mul_nonneg ha hl.le]
  rw [StatePick.slope,ite_eq_right hq.ne']
  by_cases hsmall : a ≤ √M*b
  · apply le_add_of_le_of_nonneg
    · rw [residual hp ha hb]
      have hc : a/(a+M*b) ≤ (√M)⁻¹ := by
        rw [div_le_iff₀ (by positivity),← div_eq_inv_mul,le_div_iff₀ (by positivity)]
        have h := mul_le_mul_of_nonneg_left hsmall (sqrt_nonneg M)
        rw [← mul_assoc,Real.mul_self_sqrt hp.le] at h
        linarith only [h,ha]
      have h := pow_le_pow_left₀ (by positivity) hc 2
      rw [inv_pow,Real.sq_sqrt hp.le] at h
      rw [div_eq_mul_inv a M]
      exact mul_le_mul_of_nonneg_left h ha
    exact div_nonneg (mul_nonneg (by norm_num)
      (by linarith only [scale_log ha hq,he])) hl.le
  have hbig : √M*b < a := lt_of_not_ge hsmall
  have hh := Real.log_le_log (by positivity) hbig.le
  rw [Real.log_mul (by positivity) hq.ne',Real.log_sqrt hp.le] at hh
  apply hmax.trans
  apply le_add_of_nonneg_of_le (by positivity)
  rw [le_div_iff₀ hl]
  linarith only [mul_le_mul_of_nonneg_left hh ha,mul_le_mul_of_nonneg_left hM ha,hq,he]

end LogRank.SlotSmooth
