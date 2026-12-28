module
public import KhanBounds.Necessary

@[expose] public section

namespace MF25.PrefixFreedom
open Polynomial MultiplicationBudget MultiplicationBudget.KhanBounds
open MultiplicationBudget.ReverseBounds MultiplicationBudget.BudgetAsymptotics.Circuit
noncomputable section
variable {K : Type} [Field K] {V : Space K} {u : K[X]} {D : Finset ℕ}

def LowSame (A : ℕ) (V W : Space K) : Prop :=
  ∀ p : K[X], p.natDegree ≤ A → p ∈ W → p ∈ V

theorem low_adjoin {A : ℕ} (piv : Pivots V D) (_hu : u ≠ 0)
    (hz : u.natDegree ∉ D) (ha : A < u.natDegree) :
    LowSame A V (adjoin V u) := by
  intro p hp hm
  by_contra hn
  exact (not_le_of_gt ha) ((new_pivot_le piv hz hm hn).trans hp)
end
end MF25.PrefixFreedom
