import BReflection.OcticDirectT2Weights
import BReflection.OcticDirectT2B0
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT2Pairs0:List OuterSlicePair := [⟨qDT2W0,qDV0_0⟩,⟨qDT2W1,qDV1_0⟩,⟨qDT2W2,qDV2_0⟩,⟨qDT2W3,qDV3_0⟩,⟨qDT2W4,qDV4_0⟩,⟨qDT2W5,qDV5_0⟩,⟨qDT2W6,qDV6_0⟩,⟨qDT2W7,qDV7_0⟩,⟨qDT2B0_0,qDG0⟩,⟨qDT2B0_1,qDG1⟩,⟨qDT2B0_2,qDG2⟩,⟨qDT2B0_3,qDG3⟩,⟨qDT2B0_4,qDG4⟩,⟨qDT2B0_5,qDG5⟩,⟨qDT2B0_6,qDG6⟩,⟨qDT2B0_7,qDG7⟩,⟨qDT2B0_8,qDG8⟩,⟨qDT2B0_9,qDG9⟩]
theorem qDT2C0_bound:outerBoundOK 11 qDT2Pairs0=true:=by decide +kernel
end
end MultiplicationBudget.BReflection.OcticRank
