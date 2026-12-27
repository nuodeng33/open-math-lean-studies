import BReflection.OcticDirectT3Weights
import BReflection.OcticDirectT3B0
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT3Pairs0:List OuterSlicePair := [⟨qDT3W0,qDV0_0⟩,⟨qDT3W1,qDV1_0⟩,⟨qDT3W2,qDV2_0⟩,⟨qDT3W3,qDV3_0⟩,⟨qDT3W4,qDV4_0⟩,⟨qDT3W5,qDV5_0⟩,⟨qDT3W6,qDV6_0⟩,⟨qDT3W7,qDV7_0⟩,⟨qDT3B0_0,qDG0⟩,⟨qDT3B0_1,qDG1⟩,⟨qDT3B0_2,qDG2⟩,⟨qDT3B0_3,qDG3⟩,⟨qDT3B0_4,qDG4⟩,⟨qDT3B0_5,qDG5⟩,⟨qDT3B0_6,qDG6⟩,⟨qDT3B0_7,qDG7⟩,⟨qDT3B0_8,qDG8⟩,⟨qDT3B0_9,qDG9⟩]
theorem qDT3C0_bound:outerBoundOK 11 qDT3Pairs0=true:=by decide +kernel
end
end MultiplicationBudget.BReflection.OcticRank
