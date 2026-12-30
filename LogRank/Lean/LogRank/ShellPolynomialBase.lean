module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The monic recurrence for the signed sums on a Hamming sphere. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Shell

def poly (n : ℕ) (X : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => X
  | j+2 => X * poly n X (j+1) - (j+1:ℝ) * ((n:ℝ)-j) * poly n X j

end LogRank.Shell
