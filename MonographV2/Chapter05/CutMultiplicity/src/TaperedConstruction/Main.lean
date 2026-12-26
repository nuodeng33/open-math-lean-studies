module

public import TaperedConstruction.Limits
public import Connections.SecondTermInputs

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

open Filter SecondTerm AlgebraicBoundary

/-- The genuine forward input to the original real second-term problem. -/
theorem exact_through : ExactThrough :=
  ⟨48,real_evaluation⟩

theorem forward : Forward :=
  forward_of_exact_through exact_through

/-- The reverse bound is the remaining half of the deficit asymptotic. -/
theorem two_term_iff_reverse : TwoTerm ↔ ReverseBound :=
  two_term_iff_inputs.trans (and_iff_right forward)

theorem fractional_iff_reverse : Fractional ↔ ReverseBound :=
  fractional_iff_inputs.trans (and_iff_right forward)

theorem bounded_iff_reverse : BoundedRemainder ↔ ReverseBound :=
  fractional_iff_bounded.symm.trans fractional_iff_reverse

theorem of_obstructions (h : RationalObstructions) :
    TwoTerm ∧ BoundedRemainder ∧ ∀ᶠ m : ℕ in atTop, 0 < deficit m :=
  of_construction_and_obstructions exact_through h

end
end MultiplicationBudget.TaperedConstruction
