import SecondPoleLinkPeakDirectionCheck

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 9600000
set_option maxRecDepth 62000
set_option exponentiation.threshold 2048


theorem stage0 : Expr.agrees 1 (adjusted 0)
    (Expr.lit (stamped (order 0) (equations 0)))=true := by decide +kernel

#print axioms stage0

theorem stage1 : Expr.agrees 1 (adjusted 1)
    (Expr.lit (stamped (order 1) (equations 1)))=true := by decide +kernel

#print axioms stage1

theorem stage2 : Expr.agrees 1 (adjusted 2)
    (Expr.lit (stamped (order 2) (equations 2)))=true := by decide +kernel

#print axioms stage2

theorem stage3 : Expr.agrees 1 (adjusted 3)
    (Expr.lit (stamped (order 3) (equations 3)))=true := by decide +kernel

#print axioms stage3

theorem stage4 : Expr.agrees 1 (adjusted 4)
    (Expr.lit (stamped (order 4) (equations 4)))=true := by decide +kernel

#print axioms stage4

theorem stage5 : Expr.agrees 1 (adjusted 5)
    (Expr.lit (stamped (order 5) (equations 5)))=true := by decide +kernel

#print axioms stage5

theorem stage6 : Expr.agrees 1 (adjusted 6)
    (Expr.lit (stamped (order 6) (equations 6)))=true := by decide +kernel

#print axioms stage6
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional
