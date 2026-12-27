module
public import Bndry195.Unit
public import SecondPoleLinkPeakDirectionRequirements
@[expose] public section
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Pending

theorem original195 : orig195 = MultiplicationBudget.BReflection.Bndry195.rows := rfl

theorem true195 : Need195 := by
  change excludes 7 2502 orig195
  rw [original195]
  exact from_unit MultiplicationBudget.BReflection.Bndry195.unit

#print axioms original195
#print axioms true195
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Pending
