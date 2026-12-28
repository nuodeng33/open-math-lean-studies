module

public import BudgetAsymptotics.Profiles
import Mathlib.Tactic.FinCases

@[expose] public section

namespace MultiplicationBudget.BudgetAsymptotics
noncomputable section

/-- The first eligible row, so a shared endpoint belongs to the earlier row. -/
theorem profile_exists {d : ℝ} (h : d ∈ Set.Ioc (2/9 : ℝ) (4/9)) :
    ∃ i : Fin 8, d ∈ Set.Ioc (left i) (right i) ∧ ∀ j < i, right j < d := by
  have hh : ∃ i : Fin 8, d ∈ Set.Ioc (left i) (right i) := by
    have h0 := h.1
    by_cases b : d ≤ 17/72
    · exact ⟨0, by norm_num [Set.mem_Ioc, left, right, table] at h0 b ⊢; exact ⟨h0, b⟩⟩
    have h1 := lt_of_not_ge b
    by_cases b : d ≤ 17/64
    · exact ⟨1, by norm_num [Set.mem_Ioc, left, right, table] at h1 b ⊢; exact ⟨h1, b⟩⟩
    have h2 := lt_of_not_ge b
    by_cases b : d ≤ 17/56
    · exact ⟨2, by norm_num [Set.mem_Ioc, left, right, table] at h2 b ⊢; exact ⟨h2, b⟩⟩
    have h3 := lt_of_not_ge b
    by_cases b : d ≤ 11/32
    · exact ⟨3, by norm_num [Set.mem_Ioc, left, right, table] at h3 b ⊢; exact ⟨h3, b⟩⟩
    have h4 := lt_of_not_ge b
    by_cases b : d ≤ 3/8
    · exact ⟨4, by norm_num [Set.mem_Ioc, left, right, table] at h4 b ⊢; exact ⟨h4, b⟩⟩
    have h5 := lt_of_not_ge b
    by_cases b : d ≤ 2/5
    · exact ⟨5, by norm_num [Set.mem_Ioc, left, right, table] at h5 b ⊢; exact ⟨h5, b⟩⟩
    have h6 := lt_of_not_ge b
    by_cases b : d ≤ 3/7
    · exact ⟨6, by norm_num [Set.mem_Ioc, left, right, table] at h6 b ⊢; exact ⟨h6, b⟩⟩
    have h7 := lt_of_not_ge b
    have h8 := h.2
    exact ⟨7, by norm_num [Set.mem_Ioc, left, right, table] at h7 h8 ⊢; exact ⟨h7, h8⟩⟩
  obtain ⟨i, hi⟩ := hh
  refine ⟨i, hi, fun j hj => lt_of_le_of_lt ?_ hi.1⟩
  fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [left,right,table] at hj ⊢

theorem profile_uniform {d : ℝ} (h : d ∈ Set.Ioc (2/9 : ℝ) (4/9)) :
    ∃ i : Fin 8, d ∈ Set.Ioc (left i) (right i) ∧ (∀ j < i, right j < d) ∧
      613/1000 ≤ (table i).value d := by
  obtain ⟨i, hi, hfirst⟩ := profile_exists h
  exact ⟨i, hi, hfirst, table_bound i ⟨hi.1.le,hi.2⟩⟩

end
end MultiplicationBudget.BudgetAsymptotics
