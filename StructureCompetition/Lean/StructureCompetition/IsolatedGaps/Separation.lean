module

public import StructureCompetition.IsolatedGaps.Worst

/-! Independent joint errors in the comparison model for the three indicated budgets. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module MomentComparison
open scoped Polynomial
noncomputable section

theorem positive_window (l : Level) (c : ℝ) :
    0 < jointError l c ↔ |displacement l c| < 1/2 := by
  have h : 0 ≤ jointError l c := (closedModel l c).error_nonneg
  rw [lt_iff_le_and_ne,and_iff_right h,ne_eq,eq_comm,joint_zero,not_le]

theorem isolated_error (j l : Level) :
    0 < jointError l j.budget ↔ l = j := by
  rw [positive_window,← joint_gap,isolate]

theorem off_error {j l : Level} (h : l ≠ j) : jointError l j.budget = 0 := by
  rw [joint_zero,← not_lt,← positive_window,isolated_error]
  exact h

theorem no_transfer {j l : Level} (h : l ≠ j) (C α : ℝ) (hα : 0 < α) :
    C * jointError l j.budget ^ α < jointError j j.budget := by
  rw [off_error h,Real.zero_rpow hα.ne',mul_zero,isolated_error]

theorem separate_errors (C α : ℝ) (hα : 0 < α) :
    C * jointError .seven 6 ^ α < jointError .six 6 ∧
    C * jointError .six 7 ^ α < jointError .seven 7 ∧
    C * jointError .seven 8 ^ α < jointError .eight 8 := by
  have hb (l : Level) : (l.budget:ℝ) = match l with
      | .six => 6
      | .seven => 7
      | .eight => 8 := by cases l <;> norm_num [Level.budget,Level.k]
  have h₆ := no_transfer (by decide : Level.seven ≠ Level.six) C α hα
  have h₇ := no_transfer (by decide : Level.six ≠ Level.seven) C α hα
  have h₈ := no_transfer (by decide : Level.seven ≠ Level.eight) C α hα
  rw [hb] at h₆ h₇ h₈
  exact ⟨h₆,h₇,h₈⟩

theorem worst_attained (l : Level) (c : ℝ) :
    ∃ x : EuclideanAt l.degree, ‖x‖ = 1 ∧ (closedModel l c).miss x = jointError l c :=
  (closedModel l c).worst

theorem bounded_error (l : Level) (c : ℝ) :
    0 ≤ jointError l c ∧ jointError l c < 1 :=
  ⟨(closedModel l c).error_nonneg,(closedModel l c).error_lt⟩

end

end StructureCompetition.IsolatedGaps
