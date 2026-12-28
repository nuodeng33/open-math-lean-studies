module

public import LogRank.GapEntry

/-! Uniform cost of the coefficient with no asymptotic qualifications. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Gap

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square

theorem hit_sq (l : ℕ) :
    75 * (1 + en (vector l))^2 * (hit l)^2 = (256:ℝ)⁻¹ ^ l := by
  have h := leading_ratio l
  simp only [coef,Bool.false_eq_true,ite_false,ite_true] at h
  have h' := congrArg (fun t : ℝ => t^2) h
  rw [hit_formula,mul_pow,inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),← inv_amp]
  linarith only [h']

theorem hit_price (l : ℕ) : 1/((169:ℝ) * 256^l) ≤ (hit l)^2 := by
  have hh : en (vector l) ≤ 1/2 := by
    rw [vec_energy]
    linarith only [reg_small l]
  have he := en_nn (vector l)
  have hu : 75 * (1+en (vector l))^2 ≤ 169 := by
    nlinarith only [hh,he]
  rw [mul_comm (169:ℝ),← div_div,one_div,← inv_pow,← hit_sq,div_le_iff₀ (by norm_num)]
  exact (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans_eq (mul_comm _ _)

end LogRank.Gap
