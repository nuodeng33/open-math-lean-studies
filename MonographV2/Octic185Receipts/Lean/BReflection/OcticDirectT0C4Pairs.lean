import BReflection.OcticDirectT0Weights
import BReflection.OcticDirectT0B4
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT0Pairs4:List OuterSlicePair := [⟨qDT0W0,qDV0_4⟩,⟨qDT0W1,qDV1_4⟩,⟨qDT0W2,qDV2_4⟩,⟨qDT0W3,qDV3_4⟩,⟨qDT0W4,qDV4_4⟩,⟨qDT0W5,qDV5_4⟩,⟨qDT0W6,qDV6_4⟩,⟨qDT0W7,qDV7_4⟩,⟨qDT0B4_0,qDG0⟩,⟨qDT0B4_1,qDG1⟩,⟨qDT0B4_2,qDG2⟩,⟨qDT0B4_3,qDG3⟩,⟨qDT0B4_4,qDG4⟩,⟨qDT0B4_5,qDG5⟩,⟨qDT0B4_6,qDG6⟩,⟨qDT0B4_7,qDG7⟩,⟨qDT0B4_8,qDG8⟩,⟨qDT0B4_9,qDG9⟩]
theorem qDT0C4_bound:outerBoundOK 10 qDT0Pairs4=true:=by decide +kernel
end
end MultiplicationBudget.BReflection.OcticRank
