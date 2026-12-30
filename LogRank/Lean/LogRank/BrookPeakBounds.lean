module

public import LogRank.BrookPeakRight

/-! Numerical estimates at a weighted peak of the two energies. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Real
variable {H Z h z p H' Z' L : ℝ}

theorem peak_budget (hl : 2^48 ≤ L) (hu : L ≤ 2^100)
    (hH : 0 ≤ H) (hZ : 0 ≤ Z) (hh : 0 ≤ h) (hz : 0 ≤ z)
    (rH : h - H/1000000 ≤ H')
    (rZ : z + 2*Z - (z+Z+h+H)/2^120 ≤ Z')
    (hm : H' + L*Z' ≤ 399/200 * (H+L*Z)) :
    h + L*(Z+z)/256 ≤ 3*H := by
  have hp : 1 ≤ L := le_trans (by norm_num) hl
  have hn : 0 ≤ L := zero_le_one.trans hp
  have hs := mul_le_mul_of_nonneg_left rZ hn
  have hb := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ z+Z+h+H)
  have ha := le_mul_of_one_le_left hz hp
  have hc := le_mul_of_one_le_left hZ hp
  norm_num at hs hb
  linarith only [hm,hs,rH,hb,hH,hZ,hh,hz,ha,hc]

private theorem peak_error (hl : 2^48 ≤ L)
    (hH : 0 ≤ H) (hZ : 0 ≤ Z) (hh : 0 ≤ h) (hz : 0 ≤ z)
    (hb : h + L*(Z+z)/256 ≤ 3*H) :
    1024*√(H+h)*√(Z+z) ≤ H/8 := by
  have hl' := mul_le_mul_of_nonneg_right hl (add_nonneg hZ hz)
  have h₁ : H+h ≤ 4*H := by linarith only [hb,hl',hZ,hz]
  have h₂ : Z+z ≤ H/(2^30) := by linarith only [hb,hl',hH,hh,hZ,hz]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (add_nonneg hH hh),Real.sq_sqrt (add_nonneg hZ hz),mul_assoc]
  have he := mul_le_mul h₁ h₂ (add_nonneg hZ hz) (by positivity)
  norm_num
  linarith only [he,sq_nonneg H]

theorem peak_scalar (hl : 2^48 ≤ L) (hu : L ≤ 2^100)
    (hH : 0 ≤ H) (hZ : 0 ≤ Z) (hh : 0 ≤ h) (hz : 0 ≤ z) (hp : 0 ≤ p)
    (rH : h - H/1000000 ≤ H')
    (rZ : z + 2*Z - (z+Z+h+H)/2^120 ≤ Z')
    (rO : H ≤ √(H*p) + 1024*√(H+h)*√(Z+z))
    (hm : H' + L*Z' ≤ 399/200 * (H+L*Z)) :
    H ≤ 2*p ∧ L*Z ≤ 2048*p := by
  have hb := peak_budget hl hu hH hZ hh hz rH rZ hm
  have he := peak_error hl hH hZ hh hz hb
  have ha : √(H*p) ≤ (H+p)/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (mul_nonneg hH hp)]
    nlinarith only [sq_nonneg (H-p)]
  have h : H ≤ 2*p := by linarith only [ha,he,rO,hp]
  have hn : 0 ≤ L := le_trans (by norm_num) hl
  exact ⟨h,by linarith only [hb,h,hh,hp,mul_nonneg hn hz]⟩

end LogRank.Square.Fast.Brook
