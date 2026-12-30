module

public import LogRank.MatchScalePrice

/-! One tail estimate suffices for every integer moment used
in the rank descent. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.MatchScale

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d p t a e r : ℕ}


theorem level (h : Room d e t) {x : ℝ} (hx : x ≤ ((t:ℝ)^(4*d+30))⁻¹) :
    2*((t:ℝ)^(6*d+32)*x)+2*(1+(t:ℝ)^(2*d+3)) ≤ (t:ℝ)^(2*d+4) := by
  have ht := h.real
  have hp : 0 < (t:ℝ) := by linarith only [ht]
  have hu := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (t:ℝ)^(6*d+32))
  have heq : (t:ℝ)^(6*d+32) * ((t:ℝ)^(4*d+30))⁻¹ = (t:ℝ)^(2*d+2) := by
    rw [← div_eq_mul_inv,show 6*d+32=2*d+2+(4*d+30) by omega,pow_add,
      mul_div_cancel_right₀ _ (by positivity)]
  have hb := hu.trans_eq heq
  have hh : (t:ℝ)^(2*d+2) ≤ (t:ℝ)^(2*d+3) :=
    pow_le_pow_right₀ (by linarith only [ht]) (by omega)
  have h₁ : 1 ≤ (t:ℝ)^(2*d+3) := one_le_pow₀ (by linarith only [ht])
  rw [show 2*d+4=2*d+3+1 by omega,pow_succ' (t:ℝ) (2*d+3)]
  linarith only [hb,hh,h₁,mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (t:ℝ)^(2*d+3))]

theorem threshold (h : Room d e t) :
    (t:ℝ)^(6*d+32) * (((↑(t^d):ℝ)⁻¹)^2 * (1/(t:ℝ)^(2*d+28))) = (t:ℝ)^(2*d+4) := by
  have hp : 0 < (t:ℝ) := by exact_mod_cast h.pos
  rw [Nat.cast_pow,inv_pow,← pow_mul,← mul_assoc,← div_eq_mul_inv,mul_one_div,
    div_eq_iff (by positivity),div_eq_iff (by positivity),← pow_add,← pow_add]
  congr 1
  omega

theorem rare (h : Room d e t) (ha : (a:ℝ) ≤ (t:ℝ)^(2*d+1)) :
    2*exp (-(t:ℝ)^(2*d+3)) ≤ 1/(t:ℝ)^((2*d+28)*(d*a)) := by
  have ht := h.real
  have hp : 0 < (t:ℝ) := by linarith only [ht]
  have ht₁ : 1 ≤ (t:ℝ)^(2*d+2) := one_le_pow₀ (by linarith only [ht])
  have hm : (a:ℝ)*log t ≤ (t:ℝ)^(2*d+2) := by
    rw [show 2*d+2=2*d+1+1 by omega,pow_succ]
    exact mul_le_mul ha (by linarith only [log_le_sub_one_of_pos hp])
      (log_nonneg (by linarith only [ht])) (by positivity)
  have hb : (2*(d:ℝ)+28)*d+16 ≤ t := by exact_mod_cast h.base
  have hx : 1 + (↑((2*d+28)*(d*a)):ℝ)*log t ≤ (t:ℝ)^(2*d+3) := by
    rw [show 2*d+3=2*d+2+1 by omega,pow_succ']
    push_cast
    linarith only [ht₁,mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (t:ℝ)^(2*d+2)),
      mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (2*(d:ℝ)+28)*d)]
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by positivity),one_mul]
  apply le_trans _ (exp_le_exp.mpr hx)
  rw [exp_add,exp_natCast_mul,exp_log hp]
  exact mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (1:ℝ)]) (by positivity)

end LogRank.MatchScale
