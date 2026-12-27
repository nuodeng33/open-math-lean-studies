import BReflection.OcticDirectT1Weights
import BReflection.OcticDirectT1B0
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT1Pairs0:List OuterSlicePair := [⟨qDT1W0,qDV0_0⟩,⟨qDT1W1,qDV1_0⟩,⟨qDT1W2,qDV2_0⟩,⟨qDT1W3,qDV3_0⟩,⟨qDT1W4,qDV4_0⟩,⟨qDT1W5,qDV5_0⟩,⟨qDT1W6,qDV6_0⟩,⟨qDT1W7,qDV7_0⟩,⟨qDT1B0_0,qDG0⟩,⟨qDT1B0_1,qDG1⟩,⟨qDT1B0_2,qDG2⟩,⟨qDT1B0_3,qDG3⟩,⟨qDT1B0_4,qDG4⟩,⟨qDT1B0_5,qDG5⟩,⟨qDT1B0_6,qDG6⟩,⟨qDT1B0_7,qDG7⟩,⟨qDT1B0_8,qDG8⟩,⟨qDT1B0_9,qDG9⟩]
theorem qDT1C0_bound:outerBoundOK 11 qDT1Pairs0=true:=by decide +kernel
end
end MultiplicationBudget.BReflection.OcticRank
