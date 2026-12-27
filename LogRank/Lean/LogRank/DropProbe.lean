module

public import LogRank.CorrectionResult

/-! Deleting a row tests the reverse direction of the rate bound.
A finite comparison suffices even if there is a lower cutoff. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

variable {K p a : ℕ} {m w : ℝ}

theorem deleted (hm : 1 ≤ m) (ha : 2 ≤ a) (hk : K ≤ a)
    (hd : m ≤ (m+1)*(max (1/2) w)^a) :
    m*(K*(1-w)) ≤ 1 := by
  have hp : 1/2 ≤ w := by
    by_contra! hx
    rw [max_eq_left hx.le] at hd
    have ht := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) ha
    nlinarith only [hm,hd,mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ m+1)]
  rw [max_eq_right hp] at hd
  rcases le_total 1 w with he|he
  · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr he))).trans zero_le_one
  have ht := one_add_mul_le_pow (show -2 ≤ 1-w by linarith) a
  have hv : (1+a*(1-w))*w^a ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right ht (pow_nonneg (by linarith) _)).trans
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have hx := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ 1+a*(1-w) from add_nonneg zero_le_one
      (mul_nonneg (by positivity) (sub_nonneg.mpr he)))
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hk) (sub_nonneg.mpr he)) (by linarith))
  linarith only [hx,mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ m+1)]

end LogRank.Correlation
