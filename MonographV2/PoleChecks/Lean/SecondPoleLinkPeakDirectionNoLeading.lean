import SecondPoleLinkPeakDirectionExclude
import SecondPoleLinkPeakDirectionLeadingPlace

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open MultiplicationBudget.BReflection.GeometricMass.Peak

theorem no_leading (B : Pending.Boundary) (done : AxisExcluded) :
    ¬ At31 leadingPoint :=
  fun h => no_place B done (place_of_leading h)

#print axioms no_leading

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31

