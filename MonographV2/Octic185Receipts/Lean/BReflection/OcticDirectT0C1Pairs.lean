import BReflection.OcticDirectT0Weights
import BReflection.OcticDirectT0B1
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT0Pairs1:List OuterSlicePair := [⟨qDT0W0,qDV0_1⟩,⟨qDT0W1,qDV1_1⟩,⟨qDT0W2,qDV2_1⟩,⟨qDT0W3,qDV3_1⟩,⟨qDT0W4,qDV4_1⟩,⟨qDT0W5,qDV5_1⟩,⟨qDT0W6,qDV6_1⟩,⟨qDT0W7,qDV7_1⟩,⟨qDT0B1_0,qDG0⟩,⟨qDT0B1_1,qDG1⟩,⟨qDT0B1_2,qDG2⟩,⟨qDT0B1_3,qDG3⟩,⟨qDT0B1_4,qDG4⟩,⟨qDT0B1_5,qDG5⟩,⟨qDT0B1_6,qDG6⟩,⟨qDT0B1_7,qDG7⟩,⟨qDT0B1_8,qDG8⟩,⟨qDT0B1_9,qDG9⟩]
theorem qDT0C1_bound:outerBoundOK 10 qDT0Pairs1=true:=by decide +kernel
end
end MultiplicationBudget.BReflection.OcticRank
