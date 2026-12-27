import BReflection.OcticDirectT3Weights
import BReflection.OcticDirectT3B3
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT3Pairs3:List OuterSlicePair := [⟨qDT3W0,qDV0_3⟩,⟨qDT3W1,qDV1_3⟩,⟨qDT3W2,qDV2_3⟩,⟨qDT3W3,qDV3_3⟩,⟨qDT3W4,qDV4_3⟩,⟨qDT3W5,qDV5_3⟩,⟨qDT3W6,qDV6_3⟩,⟨qDT3W7,qDV7_3⟩,⟨qDT3B3_0,qDG0⟩,⟨qDT3B3_1,qDG1⟩,⟨qDT3B3_2,qDG2⟩,⟨qDT3B3_3,qDG3⟩,⟨qDT3B3_4,qDG4⟩,⟨qDT3B3_5,qDG5⟩,⟨qDT3B3_6,qDG6⟩,⟨qDT3B3_7,qDG7⟩,⟨qDT3B3_8,qDG8⟩,⟨qDT3B3_9,qDG9⟩,⟨qDNeg,qDOne⟩]
theorem qDT3C3_bound:outerBoundOK 11 qDT3Pairs3=true:=by decide +kernel
end
end MultiplicationBudget.BReflection.OcticRank
