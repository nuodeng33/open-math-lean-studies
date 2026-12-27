import BReflection.OcticDirectT0Weights
import BReflection.OcticDirectT0B3
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT0Pairs3:List OuterSlicePair := [⟨qDT0W0,qDV0_3⟩,⟨qDT0W1,qDV1_3⟩,⟨qDT0W2,qDV2_3⟩,⟨qDT0W3,qDV3_3⟩,⟨qDT0W4,qDV4_3⟩,⟨qDT0W5,qDV5_3⟩,⟨qDT0W6,qDV6_3⟩,⟨qDT0W7,qDV7_3⟩,⟨qDT0B3_0,qDG0⟩,⟨qDT0B3_1,qDG1⟩,⟨qDT0B3_2,qDG2⟩,⟨qDT0B3_3,qDG3⟩,⟨qDT0B3_4,qDG4⟩,⟨qDT0B3_5,qDG5⟩,⟨qDT0B3_6,qDG6⟩,⟨qDT0B3_7,qDG7⟩,⟨qDT0B3_8,qDG8⟩,⟨qDT0B3_9,qDG9⟩]
theorem qDT0C3_bound:outerBoundOK 11 qDT0Pairs3=true:=by decide +kernel
end
end MultiplicationBudget.BReflection.OcticRank
