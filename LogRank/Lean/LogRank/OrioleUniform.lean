module

public import LogRank.OrioleLarge

/-! Combine the growing parameter estimate with a finite-range bound at all real ranks, including rank zero. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oriole

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b d e j k l m n p q r s t u v z₀ B C G K : ℕ}
    {f : X → Y → Bool} {c : ℝ}
open RillRun (grades slot charge updated grade_scaled grade_shift grade_enough slot_large grades_large)


open Refine.All
variable [Fintype X] [Fintype Y]

theorem small_scale {J : ℝ} (hj : 2 ≤ J) (h : log J ≤ 2^60) :
    4800/√382 * √(J*shape J) ≤ (2:ℝ)^38 * √J := by
  have h₀ : 4800/√(382:ℝ) ≤ 250 := by
    rw [div_le_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have h₁ : √(log J) ≤ 2^30 :=
    (sqrt_le_iff).mpr ⟨by positivity,by rw [← pow_mul]; exact h⟩
  rw [Real.sqrt_mul (by linarith only [hj] : 0 ≤ J),← mul_assoc,mul_right_comm _ (√J)]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact (mul_le_mul h₀ ((shape_slack hj).trans (add_le_add_left h₁ 12))
    (Real.sqrt_nonneg _) (by norm_num)).trans (by norm_num)

theorem uniform (hf : (commMatrix f).rank ≤ r) :
    let J := 2 + log ((r:ℝ)+1)
    (detCommComplexity f:ℝ)+1 ≤ exp (√8 * √(J*log J) + 2^38*√J) := by
  intro J
  have hj : 2 ≤ J := le_add_of_nonneg_right (log_nonneg (by simp))
  rcases le_total (log J) (2^60) with h|h
  · apply (Rollover.corrected hf).trans
    exact exp_le_exp.mpr ((small_scale hj h).trans (le_add_of_nonneg_left (by positivity)))
  exact (integral h hf).trans (exp_le_exp.mpr
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))))

end LogRank.Oriole
