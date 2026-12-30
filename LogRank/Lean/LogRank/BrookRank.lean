module

public import LogRank.BrookRunLeading
public import LogRank.BrookTransfer

/-! An unconditional bound from ordinary real rank using continuous transport of the slots. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BrookRun

open Real Matrix LogRankConjecture Filter Square.Fast.Brook

theorem rank_bound :
    ∀ᶠ r : ℕ in atTop, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r →
      let J := 2+log ((r:ℝ)+1)
      (detCommComplexity f:ℝ)+1 ≤ exp (17828 / √31314000 * √(J * log J)) := by
  have hc : 2 ≤ fireConstant := by
    simpa only [fireConstant,pow_one] using
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 1 ≤ 6400))
  exact leading hc Square.Fast.Brook.inverse

theorem unrestricted :
    ∀ᶠ r : ℕ in atTop, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r →
      let J := 2+log ((r:ℝ)+1)
      (detCommComplexity f:ℝ)+1 ≤ exp ((3186/1000) * √(J * log J)) := by
  filter_upwards [rank_bound] with r hr X Y _ _ f hf
  exact (hr X Y f hf).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right coefficient.le (sqrt_nonneg _)))

end LogRank.BrookRun
