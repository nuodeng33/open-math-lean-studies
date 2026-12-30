module

public import LogRank.RefineBase
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Below the twenty-sixth threshold the direct rank protocol suffices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Refine.All

open Real
variable {J : ℝ}

/-- Work with logarithms throughout, without expanding any integer rank cap. -/
def boundary := 2 + 186770688 * log 2

set_option exponentiation.threshold 500 in
theorem log_floor (hj : 129000000 ≤ J) : 458*log 2 ≤ 17*log J := by
  have h : (2:ℝ)^458 ≤ 129000000^17 := by norm_num
  have hh := log_le_log (by positivity)
    (h.trans (pow_le_pow_left₀ (by norm_num) hj 17))
  simpa only [log_pow,Nat.cast_ofNat] using hh

theorem big_boundary : 129000000 ≤ boundary := by
  unfold boundary
  linarith only [log_two_gt_d9]

private theorem boundary_price : boundary ≤ 2633^2 * log boundary := by
  have h := log_floor big_boundary
  unfold boundary at *
  linarith only [h,log_two_gt_d9]

theorem small (hj : 2 ≤ J) (hu : J ≤ boundary) :
    J ≤ 2633 * √(J * log J) := by
  have hp : 0 < J := by linarith only [hj]
  have hl : 0 < log J := log_pos (by linarith only [hj])
  have he : J ≤ 2633^2*log J := by
    rcases le_or_gt J 4 with h|h
    · linarith only [h,log_le_log (by norm_num : (0:ℝ) < 2) hj,log_two_gt_d9]
    have h₁ := log_le_log (by norm_num : (0:ℝ) < 2^2) (by linarith only [h] : (2:ℝ)^2 ≤ J)
    rw [log_pow,Nat.cast_ofNat] at h₁
    have h₂ : 1 ≤ log J := by linarith only [h₁,log_two_gt_d9]
    have h₃ := hp.trans_le hu
    have ht := log_le_sub_one_of_pos (div_pos h₃ hp)
    rw [log_div h₃.ne' hp.ne',le_sub_iff_add_le,le_div_iff₀ hp] at ht
    have hc : J * log boundary ≤ boundary * log J := by
      linarith only [ht,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hu)]
    apply le_of_mul_le_mul_left _ h₃
    linarith only [mul_le_mul_of_nonneg_right boundary_price hp.le,hc]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he hp.le]

end LogRank.Refine.All
