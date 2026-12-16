import O4V2Bias
/-! # Quantitative comparison without a numerical Hessian -/
namespace MAIS.O4.V2.Center
noncomputable section
open Slice

theorem recover {p t h c r s d : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1/10000) (hr : r^2 ≤ 2*s)
    (hh : 3/50 ≤ h)
    (h₁ : d^2/2 + s/200 ≤ t + p^2*h - 2*p*c)
    (h₂ : |c-p*h| ≤ (1/7)*|d| + (1/500)*|r| + s/100) :
    c^2 ≤ t*h := by
  have aux (x y z : ℝ) : (x+y+z)^2 ≤ 7/5*x^2 + 7*y^2+7*z^2 := by
    linarith only [sq_nonneg (2*x-5*(y+z)),sq_nonneg (y-z)]
  have h₃ := (pow_le_pow_left₀ (abs_nonneg _) h₂ 2).trans (aux _ _ _)
  simp only [mul_pow,sq_abs] at h₃
  have h₄ : (c-p*h)^2 ≤ 3/100*d^2 + 3/10000*s := by
    linarith only [h₃,hr,mul_le_mul_of_nonneg_right hs' hs,sq_nonneg d,hs]
  have h₅ := mul_le_mul h₁ hh (by norm_num : (0:ℝ) ≤ 3/50)
    ((by positivity : 0 ≤ d^2/2+s/200).trans h₁)
  linarith only [h₄,h₅]

variable {u s d p : ℝ} (hp : Scale p) (hu : u^2 ≤ 2*s)
    (hs : 0 ≤ s) (hd : |d| ≤ 1/125)

include hp hu hs in
theorem strong {m : ℝ} (hm : |m| ≤ 3/100 * |d|) :
    d^2/2+s/200 ≤ (16/25*p^2-p/25)*d^2 +
      (1/80+p^2/100-3*p/250)*s + m*u := by
  have pl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1067/1000) hp.1 2
  have dx : 67/100 ≤ 16/25*p^2-p/25 := by linarith only [hp.2,pl]
  have sy : 1/100 ≤ 1/80+p^2/100-3*p/250 := by linarith only [hp.2,pl]
  have hmx := mul_le_mul_of_nonneg_right hm (abs_nonneg u)
  rw [← abs_mul] at hmx
  have hq := sq_nonneg (10*|d|-|u|)
  simp only [sub_sq,mul_pow,sq_abs] at hq
  linarith only [(abs_le.mp hmx).1,hq,mul_le_mul_of_nonneg_right sy hs,
    mul_le_mul_of_nonneg_right dx (sq_nonneg d),hs,hu,sq_nonneg d]

include hp hs hd in
theorem error {m e : ℝ} (he : 0 ≤ e ∧ e ≤ 1/4)
    (hm : |m| ≤ 1/500) :
    |-(p*e/2)*d + (1/50 - 16/25*p)*d^2 + m*u + (3/500-p/100)*s| ≤
      (1/7)*|d| + (1/500)*|u| + s/100 := by
  have p0 : 0 ≤ p := by linarith only [hp.1]
  have q : |-(p*e/2)| ≤ 134/1000 := by
    rw [abs_neg,abs_of_nonneg (by have := he.1; positivity)]
    linarith only [mul_le_mul hp.2 he.2 he.1 (by norm_num)]
  have r : |1/50-16/25*p| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith only [hp.1,hp.2]
  have z : |3/500-p/100| ≤ 1/100 := by
    rw [abs_le]; constructor <;> linarith only [hp.1,hp.2]
  apply le_trans (abs_add_le _ _)
  refine add_le_add ?_ (by rw [abs_mul,abs_of_nonneg hs]; exact (mul_le_mul_of_nonneg_right z hs).trans_eq (by ring))
  apply le_trans (abs_add_le _ _)
  apply add_le_add _ (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hm (abs_nonneg _))
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg d)]
  have hs' := mul_le_mul_of_nonneg_right hd (abs_nonneg d)
  rw [←sq,sq_abs] at hs'
  linarith only [mul_le_mul_of_nonneg_right q (abs_nonneg d),
    mul_le_mul_of_nonneg_right r (sq_nonneg d),hs',abs_nonneg d]

#print axioms recover
#print axioms strong
#print axioms error
end
end MAIS.O4.V2.Center

