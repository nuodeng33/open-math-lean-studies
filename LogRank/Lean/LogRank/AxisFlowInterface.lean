module

public import LogRank.AxisFlowCover
public import LogRank.AxisFlowUpper

/-! The measured coordinate weights can be used with any chosen equality test on the row alphabet. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.AxisFlow

open Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook Real
open scoped Classical
variable {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z]
    {V : Matrix I J ℝ} {F : Matrix I I ℝ}
    {a N i o h : ℕ} {κ t n : ℝ}

theorem axes_left_of [DecidableEq I] (V : Matrix I J ℝ) : axes V * (axes V)ᵀ = 1 := by
  rw [axes_left]
  ext k l
  by_cases h : k = l <;> simp [Matrix.one_apply,h]

theorem axes_right_of [DecidableEq I] (V : Matrix I J ℝ) : (axes V)ᵀ * axes V = 1 := by
  rw [axes_right]
  ext k l
  by_cases h : k = l <;> simp [Matrix.one_apply,h]

theorem shrink_diagonal [DecidableEq I] (hf : Shrink V (ridge a κ t) F) :
    F = axes V * diagonal (j V a κ t) * (axes V)ᵀ := by
  rw [shrink_diag hf]
  congr 2
  ext k l
  by_cases h : k = l <;> simp [h]

theorem cover [DecidableEq I] (hf : Shrink V (ridge a κ n) F) (ha : a = 1 ∨ a = 2)
    (hk : 0 < κ) (ht : t ≤ bandTime (N+1)) (htn : t ≤ n) :
    let B := axes V * diagonal (fun k => W (bandTime (N+1)) (clock V a κ N k) t)
    ((5:ℝ) • F + (4 * exp (-4 * (bandTime (N+1) - t))) • (1 : Matrix I I ℝ) -
      B*Bᵀ).PosSemidef := by
  intro B
  have h := single_cover hf ha hk ht htn
  dsimp only at h
  convert h using 2
  all_goals
    congr 2
    all_goals
      ext k l
      by_cases hk : k = l <;> simp [B,Matrix.one_apply,hk]

theorem at_prefix (V : Matrix I J ℝ) (a : ℕ) (κ n : ℝ) (N : ℕ) (k : I) (i : ℕ)
    (hi : clock V a κ N k ≤ i) :
    j V a κ n k ≤ 4 * W (bandTime (N+1)) (clock V a κ N k) (bandTime i) ^ 2 := by
  have he := W_at_band (bandTime (N+1)) hi
  exact (j_le_one _ _ _ _ _).trans (by nlinarith only [he])

theorem arriving (ha : a = 1 ∨ a = 2) (hk : 0 < κ)
    (hm : κ^2 * Angle.mass V ≤ 1) (N : ℕ) (n : ℝ) (k : I) :
    let i := clock V a κ N k
    j V a κ n k ≤ (2^16 * exp (-2 * max (bandTime i - n) 0)) *
      (4 * W (bandTime (N+1)) i (bandTime i)^2) := by
  intro i
  refine (j_tail ha hk hm N n k).trans ?_
  apply le_mul_of_one_le_right (by positivity)
  nlinarith only [W_at_band (bandTime (N+1)) (le_refl i)]

end LogRank.AxisFlow
