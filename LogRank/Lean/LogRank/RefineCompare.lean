module

public import LogRank.RefineResult

/-! Use the same corrected iterated logarithm as the earlier uniform bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Refine

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend
variable {X Y Z V I : Type} {a b c d j k m n p q r s t u v B C G K : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 74000

/-- Compare the two exponents at the same real rank, including the small range. -/
theorem common_scale {J : ℝ} (hj : 1 ≤ J) :
    2633*√(J*log J) ≤ 2885 * Tuned.scale J := by
  have hp := zero_lt_one.trans_le hj
  have hu := log_nonneg hj
  have hq : 0 < 1+log J := by positivity
  have h₆ : log 6 ≤ 11/6 := by
    have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6/2^3)
    rw [log_div (by norm_num) (by positivity),log_pow,Nat.cast_ofNat] at hh
    linarith only [hh,log_two_lt_d9]
  have hl := log_le_sub_one_of_pos (by positivity : (0:ℝ) < (1+log J)/6)
  rw [log_div hq.ne' (by norm_num)] at hl
  have hw := (Tuned.sides hj).1
  have hx : 5 * log J ≤ 6 * Tuned.weight J := by
    rw [Tuned.weight,log_div hp.ne' hq.ne']
    linarith only [hl,h₆]
  unfold Tuned.scale
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hx hp.le,mul_nonneg hp.le hu]

theorem compare [Fintype X] [Fintype Y] (hf : (commMatrix f).rank ≤ r) :
    let J := 2+log ((r:ℝ)+1)
    (detCommComplexity f:ℝ)+1 ≤ exp (2885*√(J*(1+log (J/(1+log J))))) := by
  intro J
  have hj : 1 ≤ J := le_trans (by norm_num : (1:ℝ) ≤ 2)
    (le_add_of_nonneg_right (log_nonneg (by simp)))
  exact (uniform hf).trans (exp_le_exp.mpr (common_scale hj))

end LogRank.Refine
