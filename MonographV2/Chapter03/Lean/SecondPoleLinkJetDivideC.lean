import SecondPoleLinkJetDivideBase

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

local instance localRatJetDivideC (T : Type) [CommRing T] [Algebra ℚ T] : Algebra ℚ (DualNumber T) :=
  secondDualRatAlgebra T

variable {E : Type} [CommRing E] [Algebra ℚ E]

theorem jet_expr_C (x : ℕ → E) :
    finiteScalePick 3 (secondBiExprEval (finiteBiLabels x) jetExprC)=evalR 41 x chartPacked044Value682 :=
  jet_expr_select x 3 jetExprC chartPacked044Value682 (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms jet_expr_C
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
