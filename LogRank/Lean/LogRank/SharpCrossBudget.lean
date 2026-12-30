module

public import LogRank.CutRankSupport

/-! Scalar costs for the matched and independent samples. The physical
threshold is t^64 while the base used in the dyadic descent is t. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet.SharpCross

open Finset Matrix Moment Compression Real

variable {t : ℝ} {n a : ℕ}

theorem match_error (ha : n^2 ≤ a) :
    (18:ℝ)^(24*a) * ((169:ℝ)^(24*a-16*a))⁻¹ ^ 2 * exp ((n:ℝ)^2) ≤ 1/2^(16*a) := by
  have hx : exp ((n:ℝ)^2) ≤ (4:ℝ)^a := by
    apply le_trans (exp_le_exp.mpr (by rw [mul_one]; exact_mod_cast ha :
      (n:ℝ)^2 ≤ (a:ℝ)*1))
    rw [exp_natCast_mul]
    exact pow_le_pow_left₀ (exp_pos _).le exp_unit_bound _
  apply le_trans (mul_le_mul_of_nonneg_left hx (by positivity))
  rw [show 24*a-16*a=8*a by omega,← inv_pow,← pow_mul,
    show 8*a*2=16*a by omega,pow_mul,pow_mul,← mul_pow,← mul_pow,
    pow_mul,← one_pow a,← div_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) a

theorem match_cost (ht : 16 ≤ t) (he : (n:ℝ) = t^64) (a : ℕ) :
    1/t^(194*(16*a)) * (2*(n:ℝ)^2)^(24*a) ≤ 1/2^(16*a) := by
  have hp : 0 < t := by linarith only [ht]
  have hh : 2*t^128 ≤ t^129 := by
    rw [pow_succ' t 128]
    exact mul_le_mul_of_nonneg_right (by linarith only [ht]) (by positivity)
  rw [he,← pow_mul,show (64:ℕ)*2=128 by decide,one_div,inv_mul_le_iff₀ (by positivity),
    mul_one_div,le_div_iff₀ (by positivity)]
  rw [show (2:ℝ)^(16*a) = 16^(4*a) by
    rw [show (16:ℝ) = 2^4 by norm_num,← pow_mul,show 4*(4*a)=16*a by omega]]
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) hh _)
    (pow_le_pow_left₀ (by norm_num) ht _)
    (by positivity) (by positivity)).trans
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by linarith only [ht]) (by omega)

theorem independent_cost (ht : 16 ≤ t) (ha : 0 < a) :
    (2:ℝ)^(24*a) * (2*(1/t^(218*(16*a)))) ≤
      1/t^(194*(16*a)) * (1/t^(22*(16*a))) := by
  have hp : 0 < t := by linarith only [ht]
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by linarith only [ht] : 2 ≤ t) (24*a+1)
  rw [← mul_assoc,← pow_succ,mul_one_div,div_mul_div_comm,one_mul,← pow_add,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_trans (mul_le_mul_of_nonneg_right hh (by positivity))
  rw [← pow_add]
  exact pow_le_pow_right₀ (by linarith only [ht]) (by omega)

end LogRank.Jet.SharpCross
