module

public import StructureCompetition.IsolatedGaps.Persistence

/-! The moving quartic pencil and the first three genuine products. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

def slopeQuartic (t : ℝ) : ℝ[X] := X^4 + C t * X^3
abbrev slopeLow (t : ℝ) := augment first (slopeQuartic t)
abbrev slopeSix (t : ℝ) := augment (slopeLow t) (X^6)
abbrev slopeSeven (t : ℝ) := augment (slopeSix t) (X^7)
abbrev slopeFourteen (t : ℝ) := augment (slopeSeven t) (X^14)
abbrev slopeTwentyOne (t : ℝ) := augment (slopeFourteen t) (X^21)
abbrev slopeOld (t : ℝ) := augment (slopeTwentyOne t) (X^28)

variable (t : ℝ)

lemma first_power {i : ℕ} (hi : i ≤ 2) : (X^i : ℝ[X]) ∈ first :=
  first_of_degree (by rwa [natDegree_X_pow])

theorem slope_low_program : Program initial 2 (slopeLow t) := by
  have h₁ : (X : ℝ[X]) ∈ first := old_mem initial_X
  have h₂ := first_power (by decide : 2 ≤ 2)
  have he : slopeQuartic t = X^2*(X^2 + C t*X) := by unfold slopeQuartic;ring
  rw [slopeLow,he]
  exact program_first.gate h₂ (first.add_mem h₂ (mul_C_mem _ h₁))

def highLeft (t : ℝ) := slopeQuartic t + C (t^2/2)*X^2
def highRight (t : ℝ) : ℝ[X] := X^2-C t*X

theorem sixth_identity : (X^6 : ℝ[X]) =
    highLeft t * highRight t + C (t^2/2)*slopeQuartic t := by
  have he : 2*C (t^2/2) = (C t)^2 := by
    rw [← map_pow,← show C (2:ℝ) = 2 from map_ofNat _ _,← map_mul]
    congr 1
    ring
  unfold highLeft highRight slopeQuartic
  linear_combination -(X^4)*he

theorem slope_six_program : Program initial 3 (slopeSix t) := by
  have h₁ : (X : ℝ[X]) ∈ slopeLow t := old_mem (old_mem initial_X)
  have h₂ : (X^2 : ℝ[X]) ∈ slopeLow t := old_mem (first_power (by decide))
  have h₄ : slopeQuartic t ∈ slopeLow t := new_mem _ _
  have ha : highLeft t ∈ slopeLow t := (slopeLow t).add_mem h₄ (mul_C_mem _ h₂)
  have hb : highRight t ∈ slopeLow t := (slopeLow t).sub_mem h₂ (mul_C_mem _ h₁)
  have he : X^6-highLeft t*highRight t ∈ slopeLow t := by
    rw [sixth_identity,add_sub_cancel_left]
    exact mul_C_mem _ h₄
  rw [slopeSix,augment_eq he]
  exact (slope_low_program t).gate ha hb

theorem slope_program : Program initial 7 (slopeOld t) := by
  have h₄ : Program initial 4 (slopeSeven t) := by
    rw [slopeSeven,show (X^7 : ℝ[X]) = X^6*X from pow_succ _ 6]
    exact (slope_six_program t).gate (new_mem _ _) (program_contains (slope_six_program t) initial_X)
  have h₅ : Program initial 5 (slopeFourteen t) := by
    rw [slopeFourteen,show (14:ℕ)=7+7 by decide,pow_add]
    exact h₄.gate (new_mem _ _) (new_mem _ _)
  have h₆ : Program initial 6 (slopeTwentyOne t) := by
    rw [slopeTwentyOne,show (21:ℕ)=14+7 by decide,pow_add]
    exact h₅.gate (new_mem _ _) (old_mem (new_mem _ _))
  rw [slopeOld,show (28:ℕ)=14+14 by decide,pow_add]
  exact h₆.gate (old_mem (new_mem _ _)) (old_mem (new_mem _ _))

end

end StructureCompetition.IsolatedGaps
