import BReflection.OcticDirectT3Weights
import BReflection.OcticDirectT3B1
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT3Pairs1:List OuterSlicePair := [⟨qDT3W0,qDV0_1⟩,⟨qDT3W1,qDV1_1⟩,⟨qDT3W2,qDV2_1⟩,⟨qDT3W3,qDV3_1⟩,⟨qDT3W4,qDV4_1⟩,⟨qDT3W5,qDV5_1⟩,⟨qDT3W6,qDV6_1⟩,⟨qDT3W7,qDV7_1⟩,⟨qDT3B1_0,qDG0⟩,⟨qDT3B1_1,qDG1⟩,⟨qDT3B1_2,qDG2⟩,⟨qDT3B1_3,qDG3⟩,⟨qDT3B1_4,qDG4⟩,⟨qDT3B1_5,qDG5⟩,⟨qDT3B1_6,qDG6⟩,⟨qDT3B1_7,qDG7⟩,⟨qDT3B1_8,qDG8⟩,⟨qDT3B1_9,qDG9⟩]
theorem qDT3C1_bound:outerBoundOK 10 qDT3Pairs1=true:=by decide +kernel
end
end MultiplicationBudget.BReflection.OcticRank
