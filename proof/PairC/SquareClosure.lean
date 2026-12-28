module

public import PairC.Necessity
public import PairC.Positive
public import PairC.Zero
public import PairC.Axis
public import PairC.Parallel
public import PairC.Singular

/-! PAIR-CHARTS. Exact moving square closure, and a complete univariate description of actual squares. -/
@[expose] public section
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
noncomputable section

theorem square_iff (p : Base) (K : Six) :
    Square p K ↔ (0 < K 0 ∧ ∃ z, PositiveRoot p K z) ∨
      (K 0 = 0 ∧ ZeroRoot p K) := by
  constructor
  · intro hs
    have h₀ : 0 ≤ K 0 := by
      obtain ⟨x,rfl⟩ := hs
      exact sq_nonneg (x 0)
    rcases h₀.eq_or_lt with h|h
    · exact .inr ⟨h.symm,ZeroRoot.of_square h.symm hs⟩
    exact .inl ⟨h,PositiveRoot.of_square h hs⟩
  rintro (⟨h,t,ht⟩|⟨h,ht⟩)
  · exact ht.to_square h
  exact ht.to_square h

theorem test_iff (p : Base) (K : Six) :
    (p,K) ∈ closure squareGraph ↔ Test p K := by
  refine ⟨necessary,?_⟩
  rintro (h|h|h|h)
  · exact subset_closure h
  · exact h.realize p
  · exact h.realize
  exact h.realize

theorem test_closed : IsClosed {x : SqData | Test x.1 x.2} := by
  suffices {x : SqData | Test x.1 x.2} = closure squareGraph by rw [this];exact isClosed_closure
  ext y
  exact (test_iff y.1 y.2).symm

end
end MultiplicationBudget.PairC
