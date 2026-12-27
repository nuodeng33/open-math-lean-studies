import SecondPoleLinkPeakDirectionCheck

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 9600000
set_option maxRecDepth 62000
set_option exponentiation.threshold 2048


theorem stage10 : Expr.agrees 1 (adjusted 10)
    (Expr.lit (stamped (order 10) (equations 10)))=true := by decide +kernel

#print axioms stage10
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional
