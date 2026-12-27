import FirstPeakPoleParity
import SecondPoleLinkPeakDirectionParity

/-! Combine the actual two pencil sums with the direction exclusions.
The three inputs below isolate the remaining interface for the degree proof.
-/
namespace MultiplicationBudget.BReflection.Semilinear
open GeometricMass.Peak SecondPole.Directional
set_option maxHeartbeats 6000000
set_option maxRecDepth 60000

theorem parity_of_chart_inputs (ht : ¬At31 tiedPoint)
    (boundary : Pending.Boundary) (axis : Chart31.AxisExcluded) :
    Even OrderedB.N ∧ ∀ y : OrderedB.Slots ℝ, ReflectionB.Ordinary y →
      Even (Nat.card (ReflectionB.Fiber y)) :=
  real_parity_of_pole_masses
    (GeometricMass.Peak.first_even ht (Chart31.no_leading boundary axis))
    (I₂_even_of_direction_certificates boundary axis)

#print axioms parity_of_chart_inputs
end MultiplicationBudget.BReflection.Semilinear
