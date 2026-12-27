import BReflection.OcticDirectT4Weights
import BReflection.OcticDirectT4B2
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT4Pairs2:List OuterSlicePair := [⟨qDT4W0,qDV0_2⟩,⟨qDT4W1,qDV1_2⟩,⟨qDT4W2,qDV2_2⟩,⟨qDT4W3,qDV3_2⟩,⟨qDT4W4,qDV4_2⟩,⟨qDT4W5,qDV5_2⟩,⟨qDT4W6,qDV6_2⟩,⟨qDT4W7,qDV7_2⟩,⟨qDT4B2_0,qDG0⟩,⟨qDT4B2_1,qDG1⟩,⟨qDT4B2_2,qDG2⟩,⟨qDT4B2_3,qDG3⟩,⟨qDT4B2_4,qDG4⟩,⟨qDT4B2_5,qDG5⟩,⟨qDT4B2_6,qDG6⟩,⟨qDT4B2_7,qDG7⟩,⟨qDT4B2_8,qDG8⟩,⟨qDT4B2_9,qDG9⟩]
theorem qDT4C2_bound:outerBoundOK 10 qDT4Pairs2=true:=by decide +kernel
end
end MultiplicationBudget.BReflection.OcticRank
