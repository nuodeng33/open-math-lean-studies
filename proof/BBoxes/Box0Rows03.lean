module
public import BBoxes.Box0Base

/-! Dyadic box 0. Each of the 33 rows is checked explicitly in the kernel. -/
@[expose] public section
namespace MultiplicationBudget.BBoxes.Box0
open MatrixCertificates.Dyadic MultiplicationBudget.Cubic32
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0


private theorem batch3 : Cell 3 ∧ Cell 4 ∧ Cell 5 := by decide +kernel
theorem cell3 : Cell 3 := batch3.1
theorem cell4 : Cell 4 := batch3.2.1
theorem cell5 : Cell 5 := batch3.2.2

end MultiplicationBudget.BBoxes.Box0
