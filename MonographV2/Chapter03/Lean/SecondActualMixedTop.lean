import SecondActualDualGrade
import SecondActualPrimeLocal
import SecondFiniteActualHighRow

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.BRowBridge
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 12000

local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource

/-- Shift both leading slots. The residual label product has the
coefficient -7 after clearing the denominator eight. -/
theorem actual_second_mixed_recenter :
    let Y := secondOriginalDualTarget
    let w := secondOriginalDualRow
    8*secondFiniteActualH =
      15*(8*w.a-3*Y.coeff 30)*(8*w.b-3*Y.coeff 29)-7*Y.coeff 30*Y.coeff 29+8*Y.coeff 27 := by
  dsimp only [secondFiniteActualH]
  ring

theorem actual_second_mixed_top :
    3*hOf secondOriginalDualTarget secondFiniteActualT=secondFiniteActualH := by
  have hy : OrderedB.Centered secondOriginalDualTarget 32 := by
    rw [←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  exact (actual_second_H_constant hy {secondOriginalDualRow with x:=0}).2.2.2.2

#print axioms actual_second_mixed_recenter
#print axioms actual_second_mixed_top
end
end MultiplicationBudget.BReflection.Semilinear
