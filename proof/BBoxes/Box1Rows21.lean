module
public import BBoxes.Box1Base

/-! Dyadic box 1. Each of the 33 rows is checked independently in the kernel. -/
@[expose] public section
namespace MultiplicationBudget.BBoxes.Box1
open MatrixCertificates.Dyadic MultiplicationBudget.Cubic32
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0


theorem cell21 : Cell 21 := by decide +kernel
theorem cell22 : Cell 22 := by decide +kernel
theorem cell23 : Cell 23 := by decide +kernel

end MultiplicationBudget.BBoxes.Box1
