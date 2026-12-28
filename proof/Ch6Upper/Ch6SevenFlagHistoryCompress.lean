module
public import ReverseBounds.History

@[expose] public section

/-! The common history interface for Chapter 6. Both uses are over the reals.
The full library already proves the compression step on its own History type. -/
namespace MultiplicationBudget.ReverseBounds
open Polynomial BudgetAsymptotics.Circuit

theorem History.compress_ch6 {K : Type} [Field K] {V : Space K} {p : K[X]}
    {m n b : ℕ} (run : Capped b V m p) (h : History b n V) :
    ∃ k ≤ n + m, ∃ W, History b k W ∧ p ∈ W :=
  History.compress run h

#print axioms History.compress_ch6
end MultiplicationBudget.ReverseBounds
