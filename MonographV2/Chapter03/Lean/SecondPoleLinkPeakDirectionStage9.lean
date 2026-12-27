import SecondPoleLinkPeakDirectionCheck

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 9600000
set_option maxRecDepth 62000
set_option exponentiation.threshold 2048


theorem stage9 : Expr.agrees 1 (adjusted 9)
    (Expr.lit (stamped (order 9) (equations 9)))=true := by decide +kernel

#print axioms stage9
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional
