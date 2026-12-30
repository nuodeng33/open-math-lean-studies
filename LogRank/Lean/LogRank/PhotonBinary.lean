module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Binary entropy and the weighted induction step for a two-way split. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Real

private theorem branch_sqrt {x : ℝ} (hx : 0 < x) :
    x * log (1/x) ≤ 2 * (√x - x) := by
  have hs := sqrt_pos.mpr hx
  have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hs)) hx.le
  rw [log_inv,Real.log_sqrt hx.le,mul_sub,mul_one] at hh
  have he : x * (√x)⁻¹ = √x := by
    rw [← div_eq_mul_inv,div_eq_iff hs.ne',mul_self_sqrt hx.le]
  rw [he] at hh
  rw [one_div,log_inv]
  linarith only [hh]

theorem binary_entropy {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    p * log (1/p) + (1-p) * log (1/(1-p)) ≤ 2 * √(p*(1-p)) := by
  have hq := sub_pos.mpr hp'
  have hx : √p ≤ 1 := by simpa only [sqrt_one] using sqrt_le_sqrt hp'.le
  have hy : √(1-p) ≤ 1 := by
    simpa only [sqrt_one] using sqrt_le_sqrt (sub_le_self 1 hp.le)
  rw [Real.sqrt_mul hp.le]
  linarith only [branch_sqrt hp,branch_sqrt hq,
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

private theorem merge_square {r β x y u v : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ β)
    (hu : 0 ≤ u) (hx : β*x^2 ≤ 4*r*u) (hy : β*y^2 ≤ 4*v) :
    β*(x+y)^2 ≤ 4*(r+1)*(u+v) := by
  rcases hr.eq_or_lt with he|he
  · subst r
    rw [mul_zero,zero_mul] at hx
    have hzero := le_antisymm hx (mul_nonneg hb (sq_nonneg x))
    rcases mul_eq_zero.mp hzero with hz|hz
    · rw [hz] at hy ⊢
      linarith only [hu,hy]
    have h : x = 0 := sq_eq_zero_iff.mp hz
    rw [h,zero_add]
    linarith only [hu,hy]
  apply le_of_mul_le_mul_left _ he
  calc
    _ ≤ (r+1)*(β*x^2 + r*(β*y^2)) := by
      linarith only [mul_nonneg hb (sq_nonneg (x-r*y))]
    _ ≤ (r+1)*(4*r*u + r*(4*v)) := mul_le_mul_of_nonneg_left
      (add_le_add hx (mul_le_mul_of_nonneg_left hy hr)) (by positivity)
    _ = _ := by ring

/-- A split of mass s+t adds one level and charges the variance of its answer. -/
theorem binary_merge {s t p β X Y Z : ℝ} {r : ℕ}
    (hs : 0 < s) (ht : 0 < t) (hp : p = s/(s+t)) (hb : 0 ≤ β)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (hl : β*(log s)^2 ≤ 4*(r:ℝ)*X) (hr : β*(log t)^2 ≤ 4*(r:ℝ)*Y)
    (hc : p*X + (1-p)*Y + β*p*(1-p) ≤ Z) :
    β*(log (s+t))^2 ≤ 4*((r:ℝ)+1)*Z := by
  have hst := add_pos hs ht
  have hp₀ := hp.trans_gt (div_pos hs hst)
  have hp₁ : p < 1 := hp.trans_lt ((div_lt_one hst).mpr (by linarith only [ht]))
  have hq := sub_pos.mpr hp₁
  have hqt : 1-p = t/(s+t) := by
    rw [eq_div_iff hst.ne',sub_mul,one_mul,hp,div_mul_cancel₀ _ hst.ne',add_sub_cancel_left]
  let x := p*log s + (1-p)*log t
  let y := p*log (1/p) + (1-p)*log (1/(1-p))
  have hid : log (s+t) = x+y := by
    have he : log (1/p) = log (s+t) - log s := by
      rw [hp,one_div,inv_div,log_div hst.ne' hs.ne']
    have hf : log (1/(1-p)) = log (s+t) - log t := by
      rw [hqt,one_div,inv_div,log_div hst.ne' ht.ne']
    dsimp only [x,y]
    rw [he,hf]
    ring
  have h₁ : β*x^2 ≤ 4*(r:ℝ)*(p*X+(1-p)*Y) := by
    dsimp only [x]
    linarith only [mul_le_mul_of_nonneg_left hl hp₀.le,mul_le_mul_of_nonneg_left hr hq.le,
      mul_nonneg (mul_nonneg hb (mul_nonneg hp₀.le hq.le)) (sq_nonneg (log s-log t))]
  have h₂ : β*y^2 ≤ 4*(β*p*(1-p)) := by
    have h₀ : 0 ≤ y := add_nonneg
      (mul_nonneg hp₀.le (log_nonneg ((one_le_div hp₀).mpr hp₁.le)))
      (mul_nonneg hq.le (log_nonneg ((one_le_div hq).mpr (sub_le_self 1 hp₀.le))))
    have hh := pow_le_pow_left₀ h₀ (binary_entropy hp₀ hp₁) 2
    rw [mul_pow,sq_sqrt (mul_nonneg hp₀.le hq.le)] at hh
    exact (mul_le_mul_of_nonneg_left hh hb).trans_eq (by ring)
  rcases hb.eq_or_lt with hzβ|_
  · rw [← hzβ,zero_mul]
    exact mul_nonneg (by positivity) hz
  rw [hid]
  exact (merge_square (Nat.cast_nonneg r) hb
    (add_nonneg (mul_nonneg hp₀.le hx) (mul_nonneg hq.le hy)) h₁ h₂).trans
      (mul_le_mul_of_nonneg_left hc (by positivity))

end LogRank.Photon
