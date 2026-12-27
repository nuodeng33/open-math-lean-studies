import SecondActualBoundaryCertified
import SecondPoleLinkPeakDirection193
import SecondPoleLinkPeakDirectionNoLeading

/-! The leading point on the characteristic-31 chart is impossible.
The full set of tests and the four independent coordinate identities from
system 193 are supplied with their original input orders. -/
namespace MultiplicationBudget.BReflection.Balanced

open GeometricMass.Peak Semilinear.SecondPole.Directional
set_option maxRecDepth 62000
set_option maxHeartbeats 8000000

theorem no_leading_actual : ¬At31 leadingPoint :=
  Chart31.no_leading Pending.certificate Chart31.axis193

#print axioms no_leading_actual
end MultiplicationBudget.BReflection.Balanced
