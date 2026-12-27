import BReflection.OcticDirectT2Weights
import BReflection.OcticDirectT2B4
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT2Pairs4:List OuterSlicePair := [⟨qDT2W0,qDV0_4⟩,⟨qDT2W1,qDV1_4⟩,⟨qDT2W2,qDV2_4⟩,⟨qDT2W3,qDV3_4⟩,⟨qDT2W4,qDV4_4⟩,⟨qDT2W5,qDV5_4⟩,⟨qDT2W6,qDV6_4⟩,⟨qDT2W7,qDV7_4⟩,⟨qDT2B4_0,qDG0⟩,⟨qDT2B4_1,qDG1⟩,⟨qDT2B4_2,qDG2⟩,⟨qDT2B4_3,qDG3⟩,⟨qDT2B4_4,qDG4⟩,⟨qDT2B4_5,qDG5⟩,⟨qDT2B4_6,qDG6⟩,⟨qDT2B4_7,qDG7⟩,⟨qDT2B4_8,qDG8⟩,⟨qDT2B4_9,qDG9⟩]
theorem qDT2C4_bound:outerBoundOK 10 qDT2Pairs4=true:=by decide +kernel
end
end MultiplicationBudget.BReflection.OcticRank
