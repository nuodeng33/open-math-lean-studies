import BReflection.OcticDirectT1Weights
import BReflection.OcticDirectT1B1
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT1Pairs1:List OuterSlicePair := [⟨qDT1W0,qDV0_1⟩,⟨qDT1W1,qDV1_1⟩,⟨qDT1W2,qDV2_1⟩,⟨qDT1W3,qDV3_1⟩,⟨qDT1W4,qDV4_1⟩,⟨qDT1W5,qDV5_1⟩,⟨qDT1W6,qDV6_1⟩,⟨qDT1W7,qDV7_1⟩,⟨qDT1B1_0,qDG0⟩,⟨qDT1B1_1,qDG1⟩,⟨qDT1B1_2,qDG2⟩,⟨qDT1B1_3,qDG3⟩,⟨qDT1B1_4,qDG4⟩,⟨qDT1B1_5,qDG5⟩,⟨qDT1B1_6,qDG6⟩,⟨qDT1B1_7,qDG7⟩,⟨qDT1B1_8,qDG8⟩,⟨qDT1B1_9,qDG9⟩,⟨qDNeg,qDOne⟩]
theorem qDT1C1_bound:outerBoundOK 10 qDT1Pairs1=true:=by decide +kernel
end
end MultiplicationBudget.BReflection.OcticRank
