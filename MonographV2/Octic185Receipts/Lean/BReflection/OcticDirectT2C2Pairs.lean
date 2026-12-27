import BReflection.OcticDirectT2Weights
import BReflection.OcticDirectT2B2
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT2Pairs2:List OuterSlicePair := [⟨qDT2W0,qDV0_2⟩,⟨qDT2W1,qDV1_2⟩,⟨qDT2W2,qDV2_2⟩,⟨qDT2W3,qDV3_2⟩,⟨qDT2W4,qDV4_2⟩,⟨qDT2W5,qDV5_2⟩,⟨qDT2W6,qDV6_2⟩,⟨qDT2W7,qDV7_2⟩,⟨qDT2B2_0,qDG0⟩,⟨qDT2B2_1,qDG1⟩,⟨qDT2B2_2,qDG2⟩,⟨qDT2B2_3,qDG3⟩,⟨qDT2B2_4,qDG4⟩,⟨qDT2B2_5,qDG5⟩,⟨qDT2B2_6,qDG6⟩,⟨qDT2B2_7,qDG7⟩,⟨qDT2B2_8,qDG8⟩,⟨qDT2B2_9,qDG9⟩,⟨qDNeg,qDOne⟩]
theorem qDT2C2_bound:outerBoundOK 10 qDT2Pairs2=true:=by decide +kernel
end
end MultiplicationBudget.BReflection.OcticRank
