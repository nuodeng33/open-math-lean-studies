import BReflection.OcticDirectT4Weights
import BReflection.OcticDirectT4B0
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT4Pairs0:List OuterSlicePair := [⟨qDT4W0,qDV0_0⟩,⟨qDT4W1,qDV1_0⟩,⟨qDT4W2,qDV2_0⟩,⟨qDT4W3,qDV3_0⟩,⟨qDT4W4,qDV4_0⟩,⟨qDT4W5,qDV5_0⟩,⟨qDT4W6,qDV6_0⟩,⟨qDT4W7,qDV7_0⟩,⟨qDT4B0_0,qDG0⟩,⟨qDT4B0_1,qDG1⟩,⟨qDT4B0_2,qDG2⟩,⟨qDT4B0_3,qDG3⟩,⟨qDT4B0_4,qDG4⟩,⟨qDT4B0_5,qDG5⟩,⟨qDT4B0_6,qDG6⟩,⟨qDT4B0_7,qDG7⟩,⟨qDT4B0_8,qDG8⟩,⟨qDT4B0_9,qDG9⟩]
theorem qDT4C0_bound:outerBoundOK 11 qDT4Pairs0=true:=by decide +kernel
end
end MultiplicationBudget.BReflection.OcticRank
