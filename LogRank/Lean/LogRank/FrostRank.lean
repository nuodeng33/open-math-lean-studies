module

public import LogRank.FrostRunLeading
public import LogRank.BasinTransfer

/-! An unconditional bound from ordinary real rank with reduced retention cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FrostRun

open Real Matrix LogRankConjecture Filter Square.Fast.Brook

theorem rank_bound :
    ∀ᶠ r : ℕ in atTop, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r →
      let J := 2+log ((r:ℝ)+1)
      (detCommComplexity f:ℝ)+1 ≤ exp (16386 / √32504000 * √(J * log J)) := by
  exact leading window_inverse

theorem unrestricted :
    ∀ᶠ r : ℕ in atTop, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r →
      let J := 2+log ((r:ℝ)+1)
      (detCommComplexity f:ℝ)+1 ≤ exp ((23/8) * √(J * log J)) := by
  filter_upwards [rank_bound] with r hr X Y _ _ f hf
  exact (hr X Y f hf).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right coefficient.le (sqrt_nonneg _)))

end LogRank.FrostRun
