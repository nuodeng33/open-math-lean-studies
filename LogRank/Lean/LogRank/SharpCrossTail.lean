module

public import LogRank.SharpCrossBudget

/-! A single tail cutoff covers all the powers needed by the descent.
The regularity price can therefore differ from the probe price. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet.SharpCross

open Finset Matrix Moment Compression Real

variable {n a : ℕ} {t x : ℝ}

theorem level (ht : 16 ≤ t) (he : (n:ℝ) = t^64) (hx : x ≤ ((n:ℝ)^6)⁻¹) :
    2*((n:ℝ)^8*x)+2*(1+t^164) ≤ t^166 := by
  have hp : 0 < t := by linarith only [ht]
  have hn : 0 < (n:ℝ) := he.symm ▸ (by positivity : 0 < t^64)
  have hu := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (n:ℝ)^8)
  have heq : (n:ℝ)^8 * ((n:ℝ)^6)⁻¹ = (n:ℝ)^2 := by
    rw [← div_eq_mul_inv,show (8:ℕ)=2+6 by decide,pow_add,
      mul_div_cancel_right₀ _ (by positivity)]
  have hb : (n:ℝ)^8*x ≤ t^164 := by
    apply (hu.trans_eq heq).trans
    rw [he,← pow_mul]
    exact pow_le_pow_right₀ (by linarith only [ht]) (by decide)
  have h₁ : 1 ≤ t^164 := one_le_pow₀ (by linarith only [ht])
  have h₂ : 6 ≤ t^2 := by linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) ht 2]
  rw [show (166:ℕ)=164+2 by decide,pow_add]
  linarith only [hb,h₁,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ t^164)]

set_option exponentiation.threshold 600 in
theorem threshold (ht : 16 ≤ t) (he : (n:ℝ) = t^64) :
    (n:ℝ)^8 * (((n:ℝ)⁻¹)^2 * (1/t^218)) = t^166 := by
  have hp : 0 < t := by linarith only [ht]
  rw [he,inv_pow,← pow_mul,← pow_mul,← mul_assoc,← div_eq_mul_inv,mul_one_div,
    div_eq_iff (by positivity),div_eq_iff (by positivity)]
  ring

theorem rare (ht : 16 ≤ t) (ha : (a:ℝ) ≤ t^160) :
    2*exp (-t^164) ≤ 1/t^(218*(16*a)) := by
  have hp : 0 < t := by linarith only [ht]
  have ht₁ : 1 ≤ t^161 := one_le_pow₀ (by linarith only [ht])
  have ht₃ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) ht 3
  have hm : (a:ℝ)*log t ≤ t^161 := by
    rw [pow_succ t 160]
    exact mul_le_mul ha (by linarith only [log_le_sub_one_of_pos hp])
      (log_nonneg (by linarith only [ht])) (by positivity)
  have hx : 1 + (↑(218*(16*a)):ℝ)*log t ≤ t^164 := by
    rw [show (164:ℕ)=161+3 by decide,pow_add]
    push_cast
    linarith only [ht₁,hm,mul_le_mul_of_nonneg_left ht₃ (by positivity : 0 ≤ t^161)]
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by positivity),one_mul]
  apply le_trans _ (exp_le_exp.mpr hx)
  rw [exp_add,exp_natCast_mul,exp_log hp]
  exact mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (1:ℝ)]) (by positivity)

end LogRank.Jet.SharpCross
