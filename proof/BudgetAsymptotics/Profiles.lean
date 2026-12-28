module

public import BudgetAsymptotics.Phase
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! The eight rows of TRANSFER-FRONT §2. The endpoint test below uses
one tangent per interval. It avoids large integer powers. -/
@[expose] public section

namespace MultiplicationBudget.BudgetAsymptotics
noncomputable section

structure Profile where
  width : Fin 7 → ℕ
  cap : ℕ

def table : Fin 8 → Profile :=
  ![⟨![1, 1, 2, 5, 7, 9, 9], 136⟩,
    ⟨![1, 1, 2, 5, 7, 8, 8], 136⟩,
    ⟨![1, 1, 2, 5, 7, 7, 7], 136⟩,
    ⟨![1, 2, 2, 7, 8, 8, 8], 176⟩,
    ⟨![1, 2, 3, 6, 8, 8, 8], 192⟩,
    ⟨![1, 1, 2, 4, 5, 5, 5], 128⟩,
    ⟨![1, 2, 3, 6, 7, 7, 7], 192⟩,
    ⟨![2, 2, 4, 8, 9, 9, 9], 256⟩]

def left : Fin 8 → ℝ :=
  ![2/9, 17/72, 17/64, 17/56, 11/32, 3/8, 2/5, 3/7]

def right (i : Fin 8) : ℝ :=
  ((table i).cap : ℝ) / (64 * (table i).width 6)

def Profile.total (p : Profile) : ℝ := ∑ j, (p.width j : ℝ)
def Profile.squares (p : Profile) : ℝ := ∑ j, (p.width j : ℝ)^2

def Profile.shortfall (p : Profile) (d : ℝ) :=
  ∑ j, (1 - 64*d/p.cap * (p.width j : ℝ))^2

def Profile.value (p : Profile) (d : ℝ) :=
  1 - Real.logb 2 d - p.shortfall d

theorem Profile.value_eq (p : Profile) (d : ℝ) :
    p.value d = phaseValue p.total p.squares p.cap d := by
  change 1 - _ - _ = 1 - _ - _
  congr 1
  unfold Profile.shortfall Profile.total Profile.squares
  simp_rw [Finset.mul_sum]
  have h : (7:ℝ) = ∑ _ : Fin 7, (1:ℝ) := by simp
  rw [h, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

def certificate : Fin 8 → ℕ × ℕ :=
  ![(13, 6), (27, 13), (19, 10), (55, 32), (57, 37), (7, 5), (25, 19), (6, 5)]

theorem table_bound (i : Fin 8) {d : ℝ} (hd : d ∈ Set.Icc (left i) (right i)) :
    613/1000 ≤ (table i).value d := by
  rw [Profile.value_eq]
  apply phase_interval (certificate i).1 (certificate i).2 _ _ _ _ _ _ _ hd
  all_goals
    fin_cases i <;>
      norm_num [certificate, left, right, table, Profile.total, Profile.squares, phaseTangent,
        Fin.sum_univ_succ]

end
end MultiplicationBudget.BudgetAsymptotics
