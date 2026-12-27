import FirstPoleTiedCertificate
import SecondActualNoLeading

/-! Neither of the two possible specializations at 31 exists. -/
namespace MultiplicationBudget.BReflection.Balanced

open GeometricMass.Peak

theorem both_points_excluded : ¬At31 tiedPoint ∧ ¬At31 leadingPoint :=
  ⟨no_tied, no_leading_actual⟩

#print axioms both_points_excluded
end MultiplicationBudget.BReflection.Balanced
