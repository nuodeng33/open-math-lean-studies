import FirstPeakPoleParity
import BothPointsExcluded

/-! The two exclusions suffice for the full first mass, independently of
the enumeration chosen for the finite set of primes. -/
namespace MultiplicationBudget.BReflection.Semilinear

set_option maxRecDepth 62000
set_option maxHeartbeats 8000000

theorem first_mass_even : ∀ i, Even (I₁ i) :=
  GeometricMass.Peak.first_even Balanced.both_points_excluded.1 Balanced.both_points_excluded.2

#print axioms first_mass_even
end MultiplicationBudget.BReflection.Semilinear
