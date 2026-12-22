module

public import ShiftProfiles.Increment

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

open Module Submodule

variable {K : Type} [Field K] {V W U : Space K} {n r j h : ℕ}

def score (V : Space K) (r : ℕ) : ℝ := (width V r:ℝ) - (r+1:ℝ)

lemma width_lower (hv : FiniteDimensional K V) (nz : V ≠ ⊥) (le : j ≤ r) :
    width V j + r ≤ width V r + j := by
  induction r, le using Nat.le_induction with
  | base => omega
  | succ r le ih =>
    have := width_step hv nz r
    omega

lemma score_base (hv : FiniteDimensional K V) (nz : V ≠ ⊥) (r : ℕ) :
    (finrank K V:ℝ) - 1 ≤ score V r := by
  have he := width_lower hv nz (Nat.zero_le r)
  have h₀ : width V 0 = finrank K V := by rw [width,shift_zero]
  rw [h₀,Nat.add_zero] at he
  unfold score
  have h : (finrank K V:ℝ)+r ≤ width V r := by exact_mod_cast he
  linarith only [h]

lemma score_mono (hv : FiniteDimensional K V) (nz : V ≠ ⊥) (le : j ≤ r) :
    score V j ≤ score V r := by
  have h : (width V j:ℝ)+r ≤ width V r + (j:ℝ) := by exact_mod_cast width_lower hv nz le
  unfold score
  linarith

lemma width_average (hv : FiniteDimensional K V) (le : j ≤ r) :
    (j+1)*width V r ≤ (r+1)*width V j := by
  induction r, le using Nat.le_induction with
  | base => exact le_rfl
  | succ r le ih =>
    apply le_of_mul_le_mul_left _ (Nat.zero_lt_succ r)
    have hm := width_marginal hv r
    nlinarith only [Nat.mul_le_mul_left (j+1) hm,Nat.mul_le_mul_left (r+2) ih]

lemma score_average (hv : FiniteDimensional K V) (h : ℕ) (le : h ≤ r) :
    (1-(h:ℝ)/(r+1:ℝ)) * score V r ≤ score V (r-h) := by
  have e : ((r-h:ℕ):ℝ) = r-(h:ℝ) := Nat.cast_sub le
  have he : (((r-h:ℕ):ℝ)+1)*width V r ≤ ((r:ℝ)+1)*width V (r-h) := by
    exact_mod_cast width_average hv (Nat.sub_le r h)
  rw [e] at he
  rw [score,score,e]
  have hp : 0 < (r:ℝ)+1 := by positivity
  field_simp
  linarith

end
end MultiplicationBudget.ShiftProfiles
