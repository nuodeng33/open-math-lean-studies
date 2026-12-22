module

public import BudgetAsymptotics.Selection
import Mathlib.Tactic.FinCases

/-! Width moments, eligibility, and the rounding loss for the eight
SEGMENT-TRANSFER profiles. -/
@[expose] public section

namespace MultiplicationBudget.BudgetAsymptotics
noncomputable section

def Profile.errorSum (p : Profile) (x : ℝ) := ∑ j, (1 - x*(p.width j : ℝ))
def Profile.errorSquare (p : Profile) (x : ℝ) := ∑ j, (1 - x*(p.width j : ℝ))^2

theorem Profile.errorSum_expand (p : Profile) (x : ℝ) :
    p.errorSum x = 7 - x * p.total := by
  simp [Profile.errorSum, Profile.total, Finset.sum_sub_distrib, Finset.mul_sum]

theorem Profile.errorSquare_expand (p : Profile) (x : ℝ) :
    p.errorSquare x = 7 - 2*x*p.total + x^2*p.squares := by
  unfold Profile.errorSquare Profile.total Profile.squares
  simp_rw [Finset.mul_sum]
  have h : (7:ℝ) = ∑ _ : Fin 7, (1:ℝ) := by simp
  rw [h, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem profile_bounds (i : Fin 8) :
    0 < (table i).cap ∧ (table i).cap ≤ 256 ∧
    0 < (table i).total ∧ (table i).total ≤ 43 ∧
    3 < 64 * left i / (table i).cap * (table i).total ∧
    6 < 64 * left i / (table i).cap * ((table i).cap - 2*(table i).total) := by
  fin_cases i <;> norm_num [table, left, Profile.total, Fin.sum_univ_succ]

theorem profile_width (i : Fin 8) (j : Fin 7) :
    0 < (table i).width j ∧ (table i).width j ≤ (table i).width 6 ∧
      (table i).width 6 ≤ 9 := by
  fin_cases i <;> fin_cases j <;> decide

theorem phase_rounding {x y e : ℝ} (p : Profile) (hx : 0 ≤ x)
    (hxy : x ≤ y) (he : y - x ≤ e) :
    p.errorSquare x ≤ p.errorSquare y + 2 * e * p.total := by
  have h₁ : 0 ≤ p.total := by unfold Profile.total; positivity
  have h₂ : 0 ≤ p.squares := by unfold Profile.squares; positivity
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxy 2) h₂
  rw [Profile.errorSquare_expand, Profile.errorSquare_expand]
  linarith [mul_le_mul_of_nonneg_right he h₁]

/-- The rounded fraction J/S in the schedule. -/
def rounded (S x : ℝ) : ℝ := (⌊S*x⌋₊:ℝ)/S

theorem rounded_bounds {S x : ℝ} (hS : 0 < S) (hx : 0 ≤ x) :
    0 ≤ rounded S x ∧ rounded S x ≤ x ∧ x - rounded S x ≤ 1/S := by
  have hf := Nat.floor_le (mul_nonneg hS.le hx)
  have hg := Nat.lt_floor_add_one (S*x)
  unfold rounded
  refine ⟨by positivity, (div_le_iff₀ hS).mpr (by linarith), ?_⟩
  field_simp
  rw [mul_comm S x] at hg
  linarith

end
end MultiplicationBudget.BudgetAsymptotics
