import BReflection.OcticDirectT0Weights
import BReflection.OcticDirectT0B2
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT0Pairs2:List OuterSlicePair := [⟨qDT0W0,qDV0_2⟩,⟨qDT0W1,qDV1_2⟩,⟨qDT0W2,qDV2_2⟩,⟨qDT0W3,qDV3_2⟩,⟨qDT0W4,qDV4_2⟩,⟨qDT0W5,qDV5_2⟩,⟨qDT0W6,qDV6_2⟩,⟨qDT0W7,qDV7_2⟩,⟨qDT0B2_0,qDG0⟩,⟨qDT0B2_1,qDG1⟩,⟨qDT0B2_2,qDG2⟩,⟨qDT0B2_3,qDG3⟩,⟨qDT0B2_4,qDG4⟩,⟨qDT0B2_5,qDG5⟩,⟨qDT0B2_6,qDG6⟩,⟨qDT0B2_7,qDG7⟩,⟨qDT0B2_8,qDG8⟩,⟨qDT0B2_9,qDG9⟩]
theorem qDT0C2_bound:outerBoundOK 10 qDT0Pairs2=true:=by decide +kernel
end
end MultiplicationBudget.BReflection.OcticRank
