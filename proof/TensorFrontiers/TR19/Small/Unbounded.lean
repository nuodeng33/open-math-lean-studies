module

public import TensorFrontiers.TR19.Small.Xor
public import TensorFrontiers.TR19.Small.FourBound
public import TensorFrontiers.TR19.Small.Tiling
public import TensorFrontiers.TR19.Small.Answer

/-! The same exact XOR count for arbitrarily long rectangles of width at most four. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Small

variable {a b c : ℕ}

/-- The complete blocks supply a matching tensor for the XOR expression
whenever the shortest side is at most eight. -/
theorem realizes_score (ha : a ≤ 8) (hbc : b ≤ c) :
    ∃ A : Table a b c, Feasible A ∧ mass A = (score a b c : ℝ) := by
  have ht := tile (.inr rfl) ha hbc
  rwa [tiled_score (d := 8) ⟨3,rfl⟩ ha hbc] at ht

theorem exact_four (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (h4 : a ≤ 4) :
    tau ![a,b,c] = 1 / Real.sqrt (score a b c : ℝ) := by
  have hpos := score_pos (by omega : 0 < a) (by omega : 0 < b) (by omega : 0 < c)
  have hm := four_bound ha hab hbc h4
  rw [tiled_score (d := 4) ⟨2,rfl⟩ h4 hbc] at hm
  exact exact_of_bound (by omega) (by omega) (by omega) (by exact_mod_cast hpos)
    hm (realizes_score (by omega) hbc)

/-- For arbitrary rectangular last modes with first mode at most four,
or for any of the 84 ordered boxes with all sides between two and eight. -/
theorem exact_xor (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (h : a ≤ 4 ∨ c ≤ 8) :
    tau ![a,b,c] = 1 / Real.sqrt (score a b c : ℝ) :=
  h.elim (exact_four ha hab hbc) (exact_three ha hab hbc)

theorem five_cube : tau ![5,5,5] = 1 / Real.sqrt 19 := by
  rw [exact_three (by decide) (by decide) (by decide) (by decide),
    show score 5 5 5 = 19 by decide +kernel]
  norm_num

theorem six_cube : tau ![6,6,6] = 1 / Real.sqrt 28 := by
  rw [exact_three (by decide) (by decide) (by decide) (by decide),
    show score 6 6 6 = 28 by decide +kernel]
  norm_num

end TensorFrontiers.TR19.Small
