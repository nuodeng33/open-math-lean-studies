module

public import LogRank.BlockBounds

/-! Two-sided estimates for the logarithm of the actual real 0/1 rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}


open LogRankConjecture Real

variable {X : Type} [Fintype X] {f : X → X → Bool}

theorem Family.log_shape (h : Family m f) :
    2*(m:ℝ) ≤ logb 2 (commMatrix f).rank ∧
    logb 2 (commMatrix f).rank ≤ 131328*(m:ℝ) := by
  have hr : 0 < (commMatrix f).rank := lt_of_lt_of_le (by positivity) h.1.1
  have hl : (2:ℝ)^(2*m) ≤ (commMatrix f).rank := by
    rw [pow_mul]
    norm_num
    exact_mod_cast h.1.1
  have hu : ((commMatrix f).rank:ℝ) ≤ 2^(131328*m) := by exact_mod_cast h.1.2
  have hb : (1:ℝ) < 2 := by norm_num
  have h₁ := logb_le_logb_of_le hb (by positivity) hl
  have h₂ := logb_le_logb_of_le hb (by positivity) hu
  rw [logb_pow,logb_self_eq_one hb,mul_one] at h₁ h₂
  push_cast at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem Family.quadratic (h : Family m f) :
    (logb 2 (commMatrix f).rank)^2 ≤ (131328:ℝ)^2 * detCommComplexity f ∧
    (detCommComplexity f:ℝ) ≤ 2048 * (logb 2 (commMatrix f).rank)^2 + 1 := by
  obtain ⟨hl,hu⟩ := h.log_shape
  have h₁ : (m:ℝ)^2 ≤ detCommComplexity f := by rw [sq]; exact_mod_cast h.2.1.1
  have h₂ : (detCommComplexity f:ℝ) ≤ 8192*m*m+1 := by exact_mod_cast h.2.1.2
  constructor
  · refine (pow_le_pow_left₀ ((show (0:ℝ) ≤ 2*m by positivity).trans hl) hu 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  apply h₂.trans
  have hs := pow_le_pow_left₀ (by positivity) hl 2
  linarith only [hs]

end LogRank.BlockLift
