module

public import LogRank.HilbertProtocol

/-! Tune a finite Hilbert sum to a chosen scale. The linear cost
is proportional to the inverse scale and the quadratic cost to
its square. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CorrectionPower

open Weighted
variable {b n l m : ℕ} {z : ℝ}

theorem tame (hz : 0 ≤ z) (ht : z < 1) (hs : 2*n*z ≤ 1) (hm : m ≤ n*l) :
    rate z^m ≤ (2:ℝ)^l := by
  have hx := one_add_mul_le_pow (show -2 ≤ -z by linarith) n
  rw [← sub_eq_add_neg] at hx
  have hu : rate z^n ≤ 2 := by
    rw [rate,inv_pow,inv_le_iff_one_le_mul₀ (pow_pos (sub_pos.mpr ht) n)]
    linarith only [hs,hx]
  apply le_trans _ (pow_le_pow_left₀ (pow_nonneg (rate_pos ht).le n) hu l)
  rw [← pow_mul]
  exact pow_le_pow_right₀ (rate_ge hz ht) hm

theorem scales (hb : 0 < b) (l : ℕ) :
    let z := (2*(b:ℝ)^2)⁻¹
    0 < z ∧ z < 1 ∧ rate z^(b^2*l) ≤ (2:ℝ)^l ∧ rate (z^2)^(b^4*l) ≤ (2:ℝ)^l := by
  let z := (2*(b:ℝ)^2)⁻¹
  have hh : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hp : 0 < z := by unfold z; positivity
  have ht : z < 1 := inv_lt_one_of_one_lt₀ (by nlinarith only [hh])
  refine ⟨hp,ht,tame hp.le ht ?_ le_rfl,tame (sq_nonneg z) (by nlinarith) ?_ le_rfl⟩
  · push_cast
    exact le_of_eq (mul_inv_cancel₀ (by positivity))
  push_cast
  field_simp
  norm_num

theorem term (a : ℕ → ℕ) (hz : 0 ≤ z) (d : ℕ) :
    z^d*(a d:ℝ) ≤ value z a d := by
  cases d with
  | zero => simp [value]
  | succ d => exact le_add_of_nonneg_left (nonneg hz a d)

end LogRank.CorrectionPower
