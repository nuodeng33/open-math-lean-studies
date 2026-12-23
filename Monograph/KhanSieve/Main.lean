module

public import KhanSieve.Budgets

/-! The strict upper bound now starts at ten products, with no limit on intermediate degrees. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds AlgebraicBoundary
noncomputable section

variable {m r b : ℕ}

theorem independent_lt (hm : 10 ≤ m) (hit : IndependentPoint b m r) : r < m*(m-1) := by
  by_cases large : 14 ≤ m
  · exact KhanBounds.independent_lt large hit
  match m with
  | 0 | 1 => omega
  | k+2 =>
    by_contra! high
    rw [show (k+2)*(k+2-1) = (k+1)^2+(k+1) by
      rw [show k+2-1 = k+1 by omega];ring] at high
    exact four_budgets hit (by omega) (by omega) high

theorem noIdentity_lt (hm : 10 ≤ m) (h : NoIdentity m r) : r < m*(m-1) :=
  independent_lt hm (point_of_noIdentity h)

theorem rational_obstruction (hm : 10 ≤ m) (hr : m*(m-1) ≤ r) :
    ∃ q : MvPolynomial (Fin (r+1)) ℚ, q ≠ 0 ∧
      ∀ v ∈ exactOutputs m r, MvPolynomial.aeval v q = 0 := by
  by_contra! h
  apply hr.not_gt
  apply noIdentity_lt hm
  intro q vanish
  by_contra bad
  obtain ⟨v,hv,hq⟩ := h q bad
  exact hq (vanish _ hv)

theorem algebraic_lt (hm : 10 ≤ m) : D m < m*(m-1) :=
  noIdentity_lt hm (D_greatest m).1

theorem real_lt (hm : 10 ≤ m) : d m < m*(m-1) :=
  (d_le_D m).trans_lt (algebraic_lt hm)

end
end MultiplicationBudget.KhanSieve
