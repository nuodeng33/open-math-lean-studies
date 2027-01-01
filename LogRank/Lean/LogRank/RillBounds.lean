module

public import LogRank.RillRight

/-! The coefficients on the auxiliary energy grow as the discount approaches two. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook.Rill

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate

variable {δ H Z h z p H' Z' L : ℝ}

theorem peak_budget (hδ : 0 < δ) (hd : δ ≤ 1) (hl : 2^48 ≤ δ*L) (hu : δ^2*L ≤ 2^100)
    (hH : 0 ≤ H) (hZ : 0 ≤ Z) (hh : 0 ≤ h) (hz : 0 ≤ z)
    (rH : h - H/1000000 ≤ H')
    (rZ : z + 2*Z - δ^2*(z+Z+h+H)/2^120 ≤ Z')
    (hm : H' + L*Z' ≤ (2-δ) * (H+L*Z)) :
    h + (δ*L)*(Z+z)/256 ≤ 3*H := by
  have hp : 1 ≤ δ*L := le_trans (by norm_num) hl
  have hn : 0 ≤ L := nonneg_of_mul_nonneg_right (zero_le_one.trans hp) hδ
  have hs := mul_le_mul_of_nonneg_left rZ hn
  have hb := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ z+Z+h+H)
  have ha := le_mul_of_one_le_left hz hp
  have hc := le_mul_of_one_le_left hZ hp
  have hL := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hn hd) hz
  norm_num at hs hb
  linarith only [hm,hs,rH,hb,hH,hZ,hh,hz,ha,hc,hL,mul_nonneg hδ.le hH]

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

theorem peak_scalar (hδ : 0 < δ) (hd : δ ≤ 1) (hl : 2^48 ≤ δ*L) (hu : δ^2*L ≤ 2^100)
    (hH : 0 ≤ H) (hZ : 0 ≤ Z) (hh : 0 ≤ h) (hz : 0 ≤ z) (hp : 0 ≤ p)
    (rH : h - H/1000000 ≤ H')
    (rZ : z + 2*Z - δ^2*(z+Z+h+H)/2^120 ≤ Z')
    (rO : H ≤ √(H*p) + 1024*√(H+h)*√(Z+z))
    (hm : H' + L*Z' ≤ (2-δ) * (H+L*Z)) :
    H ≤ 2*p ∧ δ*L*Z ≤ 2048*p := by
  have hb := peak_budget hδ hd hl hu hH hZ hh hz rH rZ hm
  have he := peak_error hl hH hZ hh hz hb
  have ha : √(H*p) ≤ (H+p)/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (mul_nonneg hH hp)]
    nlinarith only [sq_nonneg (H-p)]
  have h : H ≤ 2*p := by linarith only [ha,he,rO,hp]
  have hn : 0 ≤ δ*L := le_trans (by norm_num) hl
  exact ⟨h,by linarith only [hb,h,hh,hp,mul_nonneg hn hz]⟩

end LogRank.Square.Fast.Brook.Rill
