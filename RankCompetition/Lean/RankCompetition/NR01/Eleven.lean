module

public import RankCompetition.NR01.SwitchRadius
public import RankCompetition.NR01.ShadowFortyTwo
public import RankCompetition.NR01.ShadowFortyOne

/-!
An unrestricted rank interval and a stable two-dictionary
consequence for the same columns, with different budgets.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition Set Real
namespace RankCompetition.NR01

variable {n j r : ℕ}

theorem eleven (hl : 41 ≤ n) (hr : n ≤ 48) : Exact n 11 := by
  rcases (show n = 41 ∨ n = 42 ∨ 43 ≤ n by omega) with rfl|rfl|h
  · exact Odd.exact_41
  · exact Odd.exact_42
  exact Odd.exact_43_48 h hr

theorem eleven_prediction (hl : 41 ≤ n) (hr : n ≤ 48) :
    Exact n (prediction n) := by
  rw [show prediction n = 11 by interval_cases n <;> decide]
  exact eleven hl hr

theorem stable_nine_vs_ten (hl : 41 ≤ n) (hr : n ≤ 48) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ A : Fin n → Fin n → ℝ,
      dist (columns (slack n)) (columns A) ≤ ε →
      menuValue A 9 2 ≤ ε ∧ ∀ Y, Factors Y 10 → 2*ε ≤ dist (columns A) (columns Y) := by
  have h := robust_switch (by omega) (eleven_prediction hl hr)
  rw [show prediction n = 11 by interval_cases n <;> decide] at h
  exact h

theorem minimum_menu_ten (hl : 41 ≤ n) (hr : n ≤ 48) :
    ∀ j : ℕ, 1 ≤ j → (menuValue (slack n) 10 j = 0 ↔ 2 ≤ j) := by
  have h := (two_iff_exact (by omega)).mpr (eleven_prediction hl hr)
  rw [show prediction n = 11 by interval_cases n <;> decide] at h
  exact h

end RankCompetition.NR01
