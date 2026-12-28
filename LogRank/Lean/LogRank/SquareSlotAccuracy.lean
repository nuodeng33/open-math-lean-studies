module

public import LogRank.SquareSlotRobust

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {Z : Type} [Fintype Z] {d n : ℕ} {f q v : Key Z d → ℝ}
    {H P : Op Z d} {t ε : ℝ}

theorem projection_charge (d : ℕ) (hd : 1 ≤ d) :
    160 * 4^d * ((d:ℝ)+2) * cutFee d ≤ basePrice d := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hl : (4*((d:ℝ)+1))^2 ≤ routeFee d :=
    pow_le_pow_right₀ (by linarith) (show 2 ≤ d+1 by omega)
  have hh : 64 ≤ routeFee d :=
    (show (64:ℝ) ≤ (4*((d:ℝ)+1))^2 by nlinarith).trans hl
  have ht : 3*((d:ℝ)+2) ≤ routeFee d :=
    (show 3*((d:ℝ)+2) ≤ (4*((d:ℝ)+1))^2 by nlinarith).trans hl
  have hh' : 160*((d:ℝ)+2) ≤ routeFee d*routeFee d := by
    have hu := mul_le_mul hh ht (by positivity) (by linarith : 0 ≤ routeFee d)
    linarith
  have hg : 4^d ≤ cutFee d := by
    simpa only [pow_one,cutFee] using
      pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := d)) hd
  have hc := zero_le_one.trans (cutFee_ge d)
  rw [mul_right_comm (160:ℝ),basePrice,fee,← mul_assoc,sq,mul_assoc]
  exact mul_le_mul hh' (mul_le_mul_of_nonneg_right hg hc)
    (mul_nonneg (by positivity) hc) (mul_self_nonneg _)

theorem Probe.certified (h : Probe v t H) (ht : 1 ≤ t) (he : 0 < ε) (hb : t*ε ≤ 16)
    (hv : en v ≤ 1) (hf : en f ≤ 1) (hd : 1 ≤ d) (hn : n ≤ d)
    (hp : Moment.Contractive P) (hr : Cost (hankel v - P * hankel v) (ε^2))
    (hq : en (q-concat f f) ≤ ε^2)
    (hs : en (read (P*H) q n) ≤ ε^2*(1+Angle.mass (P*H))) :
    en (read H (concat f f) n) ≤ basePrice d * t * ε := by
  let x := read H (concat f f) n
  let y := read (P*H) (concat f f) n
  have hx : en x ≤ 2 * (en (x-y)+en y) := by simpa using en_add (x-y) y
  have h₁ := h.perturbation hf hn hp hr
  have h₂ := h.measured ht hv hn hp (concat f f) hq hs
  have hc := zero_le_one.trans (cutFee_ge d)
  have hL : ((d:ℝ)+2) * cutFee d * (ε^2*t^2) ≤
      4^d * (d+2) * cutFee d * (ε^2*t^2) := by
    rw [mul_assoc ((4:ℝ)^d) (d+2),mul_assoc ((4:ℝ)^d)]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hh : en x ≤ 10 * 4^d * ((d:ℝ)+2) * cutFee d * (ε^2*t^2) := by
    change en (x-y) ≤ _ at h₁
    change en y ≤ _ at h₂
    linarith
  apply hh.trans
  rw [mul_assoc (basePrice d)]
  have ht' := mul_nonneg (zero_le_one.trans ht) he.le
  have h₃ := mul_le_mul_of_nonneg_right hb ht'
  have h₄ := mul_le_mul_of_nonneg_left h₃
    (by positivity : 0 ≤ 10 * 4^d * ((d:ℝ)+2) * cutFee d)
  have h₅ := mul_le_mul_of_nonneg_right (projection_charge d hd) ht'
  nlinarith only [h₄,h₅]

end LogRank.Square
