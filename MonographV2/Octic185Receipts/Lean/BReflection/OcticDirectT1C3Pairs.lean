import BReflection.OcticDirectT1Weights
import BReflection.OcticDirectT1B3
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT1Pairs3:List OuterSlicePair := [⟨qDT1W0,qDV0_3⟩,⟨qDT1W1,qDV1_3⟩,⟨qDT1W2,qDV2_3⟩,⟨qDT1W3,qDV3_3⟩,⟨qDT1W4,qDV4_3⟩,⟨qDT1W5,qDV5_3⟩,⟨qDT1W6,qDV6_3⟩,⟨qDT1W7,qDV7_3⟩,⟨qDT1B3_0,qDG0⟩,⟨qDT1B3_1,qDG1⟩,⟨qDT1B3_2,qDG2⟩,⟨qDT1B3_3,qDG3⟩,⟨qDT1B3_4,qDG4⟩,⟨qDT1B3_5,qDG5⟩,⟨qDT1B3_6,qDG6⟩,⟨qDT1B3_7,qDG7⟩,⟨qDT1B3_8,qDG8⟩,⟨qDT1B3_9,qDG9⟩]
theorem qDT1C3_bound:outerBoundOK 11 qDT1Pairs3=true:=by decide +kernel
end
end MultiplicationBudget.BReflection.OcticRank
