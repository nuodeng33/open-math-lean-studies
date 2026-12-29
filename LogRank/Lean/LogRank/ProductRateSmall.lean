module

public import LogRank.ProductRateScale

/-! Compare the sparse and the centered estimates with the same target. Their validity ranges overlap at the thirtieth inverse power. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ProductRate

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real JointPick PairLaw PairEstimate
variable {a b c e p θ δ t μ : ℝ}

set_option exponentiation.threshold 2000

structure Parameters (e δ a b p θ : ℝ) : Prop where
  pos : 0 < e
  small : e ≤ 1/64
  error : δ = e^200
  ap : 0 < a
  bp : 0 < b
  pp : 0 < p
  au : a ≤ 1
  pu : p ≤ 1
  nn : 0 ≤ θ
  cheap : θ ≤ a*b*p^3*δ
  extra : θ ≤ δ^2

theorem Parameters.low (h : Parameters e δ a b p θ) :
    0 ≤ δ ∧ δ^2 ≤ δ ∧ δ ≤ e^30 ∧ 64*e^30 ≤ e^20 := by
  have hp := h.pos
  have hu := h.small
  have hl : e ≤ 1 := hu.trans (by norm_num)
  have he : e^30 ≤ e^21 := pow_le_pow_of_le_one hp.le hl (by decide)
  rw [pow_succ e 20] at he
  rw [h.error]
  exact ⟨by positivity,by rw [sq];exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hp.le hl),pow_le_pow_of_le_one hp.le hl (by decide),
    by linarith only [he,mul_le_mul_of_nonneg_right hu (pow_nonneg hp.le 20)]⟩

theorem Parameters.sparse (h : Parameters e δ a b p θ) (hb : p ≤ e^30) :
    factor a p δ * (4*b*p^2) + 2*(4*a*p)*θ + 2*θ ≤ a*b*p^3*e^20 := by
  have ha := h.ap
  have hp := h.pp
  have hb' := h.bp
  obtain ⟨_,h₁,h₂,h₃⟩ := h.low
  have hc : 2*(4*a*p)*θ ≤ 8*θ := by
    have hv := (mul_le_of_le_one_left hp.le h.au).trans h.pu
    linarith only [mul_le_mul_of_nonneg_right hv h.nn]
  have hi : 8*p+8*δ+16*δ^2+10*δ ≤ e^20 := by
    linarith only [h₁,h₂,h₃,hb,h.pp]
  unfold factor
  linarith only [hc,h.cheap,mul_le_mul_of_nonneg_left hi
    (show 0 ≤ a*b*p^3 by positivity)]

theorem Parameters.dense (h : Parameters e δ a b p θ) (hb : e^30 ≤ p) :
    b*(a*(7*δ+2*δ^2+4*θ)) + 2*θ ≤ a*b*p^3*e^20 := by
  have ha := h.ap
  have hp := h.pp
  have hb' := h.bp
  have he := h.pos
  obtain ⟨hh,h₁,_,_⟩ := h.low
  have hr : 15*δ ≤ p^3*e^20 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (pow_nonneg he.le _) hb 3) (pow_nonneg he.le _))
    rw [← pow_mul,← pow_add,h.error]
    have hx : e^200 ≤ e^111 :=
      pow_le_pow_of_le_one he.le (h.small.trans (by norm_num)) (by decide)
    rw [pow_succ e 110] at hx
    norm_num
    linarith only [hx,mul_le_mul_of_nonneg_right h.small (pow_nonneg he.le 110),
      pow_nonneg he.le 110]
  have hv : θ ≤ a*b*δ := by
    apply h.cheap.trans
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ hp.le h.pu)) hh
  have hm : 7*δ+2*δ^2+4*θ ≤ 13*δ := by linarith only [h.extra,h₁]
  linarith only [hv,mul_le_mul_of_nonneg_left hr (show 0 ≤ a*b by positivity),
    mul_le_mul_of_nonneg_left hm (show 0 ≤ a*b by positivity)]

end LogRank.ProductRate
