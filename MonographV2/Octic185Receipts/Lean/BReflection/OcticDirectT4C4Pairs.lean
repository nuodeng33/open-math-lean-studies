import BReflection.OcticDirectT4Weights
import BReflection.OcticDirectT4B4
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT4Pairs4:List OuterSlicePair := [⟨qDT4W0,qDV0_4⟩,⟨qDT4W1,qDV1_4⟩,⟨qDT4W2,qDV2_4⟩,⟨qDT4W3,qDV3_4⟩,⟨qDT4W4,qDV4_4⟩,⟨qDT4W5,qDV5_4⟩,⟨qDT4W6,qDV6_4⟩,⟨qDT4W7,qDV7_4⟩,⟨qDT4B4_0,qDG0⟩,⟨qDT4B4_1,qDG1⟩,⟨qDT4B4_2,qDG2⟩,⟨qDT4B4_3,qDG3⟩,⟨qDT4B4_4,qDG4⟩,⟨qDT4B4_5,qDG5⟩,⟨qDT4B4_6,qDG6⟩,⟨qDT4B4_7,qDG7⟩,⟨qDT4B4_8,qDG8⟩,⟨qDT4B4_9,qDG9⟩,⟨qDNeg,qDOne⟩]
theorem qDT4C4_bound:outerBoundOK 10 qDT4Pairs4=true:=by decide +kernel
end
end MultiplicationBudget.BReflection.OcticRank
