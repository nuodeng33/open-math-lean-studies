import SecondPoleLinkPeakDirectionCheck

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 9600000
set_option maxRecDepth 62000
set_option exponentiation.threshold 2048


theorem stage7 : Expr.agrees 1 (adjusted 7)
    (Expr.lit (stamped (order 7) (equations 7)))=true := by decide +kernel

#print axioms stage7

theorem stage8 : Expr.agrees 1 (adjusted 8)
    (Expr.lit (stamped (order 8) (equations 8)))=true := by decide +kernel

#print axioms stage8
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional
