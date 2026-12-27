import ActualComparison481
import Realize481

/-! Unconditional high-degree vanishing and the resulting comparison on
the actual compactified pair. -/
namespace MultiplicationBudget.DropUnion.Twisted481

theorem actual_base_vanishing : baseVanishing := by
  obtain ⟨_, _, h, _⟩ := actual_levels481
  exact base_vanishes_of_filtration h

theorem actual_group_comparison : comparisonGoal :=
  comparison_of_vanishing actual_base_vanishing

theorem actual_quotient_surjective : Function.Surjective toTwisted :=
  toTwisted_surj_of_vanishing actual_base_vanishing

#print axioms actual_base_vanishing
#print axioms actual_group_comparison
#print axioms actual_quotient_surjective
end MultiplicationBudget.DropUnion.Twisted481
