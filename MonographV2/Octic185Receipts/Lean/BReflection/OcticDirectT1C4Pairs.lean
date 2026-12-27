import BReflection.OcticDirectT1Weights
import BReflection.OcticDirectT1B4
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT1Pairs4:List OuterSlicePair := [⟨qDT1W0,qDV0_4⟩,⟨qDT1W1,qDV1_4⟩,⟨qDT1W2,qDV2_4⟩,⟨qDT1W3,qDV3_4⟩,⟨qDT1W4,qDV4_4⟩,⟨qDT1W5,qDV5_4⟩,⟨qDT1W6,qDV6_4⟩,⟨qDT1W7,qDV7_4⟩,⟨qDT1B4_0,qDG0⟩,⟨qDT1B4_1,qDG1⟩,⟨qDT1B4_2,qDG2⟩,⟨qDT1B4_3,qDG3⟩,⟨qDT1B4_4,qDG4⟩,⟨qDT1B4_5,qDG5⟩,⟨qDT1B4_6,qDG6⟩,⟨qDT1B4_7,qDG7⟩,⟨qDT1B4_8,qDG8⟩,⟨qDT1B4_9,qDG9⟩]
theorem qDT1C4_bound:outerBoundOK 10 qDT1Pairs4=true:=by decide +kernel
end
end MultiplicationBudget.BReflection.OcticRank
