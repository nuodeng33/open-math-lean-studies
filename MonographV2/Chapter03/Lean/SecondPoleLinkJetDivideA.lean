import SecondPoleLinkJetDivideBase

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

local instance localRatJetDivideA (T : Type) [CommRing T] [Algebra ℚ T] : Algebra ℚ (DualNumber T) :=
  secondDualRatAlgebra T

variable {E : Type} [CommRing E] [Algebra ℚ E]

theorem jet_expr_A (x : ℕ → E) :
    finiteScalePick 2 (secondBiExprEval (finiteBiLabels x) jetExprA)=evalR 41 x chartPacked044Value680 :=
  jet_expr_select x 2 jetExprA chartPacked044Value680 (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms jet_expr_A
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
