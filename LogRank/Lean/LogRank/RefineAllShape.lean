module

public import LogRank.RefineAllCaps

/-! A uniform logarithmic correction at the limiting leading coefficient. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Refine.All

open Real
variable {J : ℝ}

def shape (J : ℝ) := 129+log (J/(1+log J))

theorem ratio (hj : 2 ≤ J) (t : ℝ) (ht : 0 < t) (he : 4*t*log (4*t) ≤ 3*J) :
    t ≤ J/(1+log J) := by
  have hp : 0 < J := by linarith only [hj]
  have hl : 0 < log J := log_pos (by linarith only [hj])
  have h := log_le_sub_one_of_pos (show 0 < J/(4*t) by positivity)
  rw [log_div hp.ne' (by positivity),le_sub_iff_add_le,le_div_iff₀ (by positivity)] at h
  rw [le_div_iff₀ (by positivity)]
  linarith only [h,he]

theorem shape_large (hj : 116000000 ≤ J) : 129+22*log 2 ≤ shape J := by
  have ht : 4*(2:ℝ)^22*log (4*2^22) ≤ 3*J := by
    rw [show 4*(2:ℝ)^22 = 2^24 by norm_num,log_pow]
    norm_num
    linarith only [hj,log_two_lt_d9]
  have h := log_le_log (by positivity)
    (ratio (by linarith only [hj]) _ (by positivity) ht)
  rw [log_pow,Nat.cast_ofNat] at h
  exact add_le_add le_rfl h

theorem leading_sq : (72000 / √5756 : ℝ)^2 = 72000^2/5756 := by
  rw [div_pow,sq_sqrt (by norm_num)]

theorem direct (hj : 2 ≤ J) (hu : J ≤ boundary) :
    J ≤ 72000/√5756*√(J*shape J) := by
  have hp : 0 < J := by linarith only [hj]
  have hl : 0 < log J := log_pos (by linarith only [hj])
  have hs : 129 ≤ shape J :=
    le_add_of_nonneg_right (log_nonneg ((one_le_div (by positivity)).mpr
      (by linarith only [log_le_sub_one_of_pos hp])))
  have h : J ≤ 72000^2/5756*shape J := by
    rcases le_or_gt 116000000 J with h|h
    · have hb := shape_large h
      unfold boundary at hu
      linarith only [hu,hb,log_two_lt_d9]
    linarith only [h,hs]
  have hs' : 0 < shape J := by linarith only [hs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,leading_sq,sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h hp.le]

end LogRank.Refine.All
