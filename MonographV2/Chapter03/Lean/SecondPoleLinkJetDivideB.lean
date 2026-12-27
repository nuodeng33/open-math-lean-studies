import SecondPoleLinkJetDivideBase

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

local instance localRatJetDivideB (T : Type) [CommRing T] [Algebra ℚ T] : Algebra ℚ (DualNumber T) :=
  secondDualRatAlgebra T

variable {E : Type} [CommRing E] [Algebra ℚ E]

theorem jet_expr_B (x : ℕ → E) :
    finiteScalePick 1 (secondBiExprEval (finiteBiLabels x) jetExprB)=evalR 41 x chartPacked044Value681 :=
  jet_expr_select x 1 jetExprB chartPacked044Value681 (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms jet_expr_B
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
