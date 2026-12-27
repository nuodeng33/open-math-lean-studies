import BReflection.OcticDirectT2Weights
import BReflection.OcticDirectT2B1
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT2Pairs1:List OuterSlicePair := [⟨qDT2W0,qDV0_1⟩,⟨qDT2W1,qDV1_1⟩,⟨qDT2W2,qDV2_1⟩,⟨qDT2W3,qDV3_1⟩,⟨qDT2W4,qDV4_1⟩,⟨qDT2W5,qDV5_1⟩,⟨qDT2W6,qDV6_1⟩,⟨qDT2W7,qDV7_1⟩,⟨qDT2B1_0,qDG0⟩,⟨qDT2B1_1,qDG1⟩,⟨qDT2B1_2,qDG2⟩,⟨qDT2B1_3,qDG3⟩,⟨qDT2B1_4,qDG4⟩,⟨qDT2B1_5,qDG5⟩,⟨qDT2B1_6,qDG6⟩,⟨qDT2B1_7,qDG7⟩,⟨qDT2B1_8,qDG8⟩,⟨qDT2B1_9,qDG9⟩]
theorem qDT2C1_bound:outerBoundOK 10 qDT2Pairs1=true:=by decide +kernel
end
end MultiplicationBudget.BReflection.OcticRank
