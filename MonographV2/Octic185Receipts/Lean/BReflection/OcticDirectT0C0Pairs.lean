import BReflection.OcticDirectT0Weights
import BReflection.OcticDirectT0B0
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT0Pairs0:List OuterSlicePair := [⟨qDT0W0,qDV0_0⟩,⟨qDT0W1,qDV1_0⟩,⟨qDT0W2,qDV2_0⟩,⟨qDT0W3,qDV3_0⟩,⟨qDT0W4,qDV4_0⟩,⟨qDT0W5,qDV5_0⟩,⟨qDT0W6,qDV6_0⟩,⟨qDT0W7,qDV7_0⟩,⟨qDT0B0_0,qDG0⟩,⟨qDT0B0_1,qDG1⟩,⟨qDT0B0_2,qDG2⟩,⟨qDT0B0_3,qDG3⟩,⟨qDT0B0_4,qDG4⟩,⟨qDT0B0_5,qDG5⟩,⟨qDT0B0_6,qDG6⟩,⟨qDT0B0_7,qDG7⟩,⟨qDT0B0_8,qDG8⟩,⟨qDT0B0_9,qDG9⟩,⟨qDNeg,qDOne⟩]
theorem qDT0C0_bound:outerBoundOK 11 qDT0Pairs0=true:=by decide +kernel
end
end MultiplicationBudget.BReflection.OcticRank
