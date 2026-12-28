module
public import PrefixAlgebraicRank
public import ReverseBounds.Stable

@[expose] public section
namespace MF25.PrefixFreedom
open MultiplicationBudget MultiplicationBudget.ReverseBounds

/-- An actual field of definition, charged only by its transcendence rank
over the fixed coefficient field. -/
def CutSmall (F : Type) {K : Type} [Field F] [Field K] [CharZero K]
    [Algebra F K] (h : ℕ) (V : Space K) : Prop :=
  ∃ s : Finset K, Defined (generated s) V ∧ trRank (F:=F) s ≤ (h:ℕ∞)

end MF25.PrefixFreedom
