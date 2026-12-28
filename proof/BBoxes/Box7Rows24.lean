module
public import BBoxes.Box7Base

/-! Dyadic box 7. Each of the 33 rows is checked independently in the kernel. -/
@[expose] public section
namespace MultiplicationBudget.BBoxes.Box7
open MatrixCertificates.Dyadic MultiplicationBudget.Cubic32
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0


theorem cell24 : Cell 24 := by decide +kernel
theorem cell25 : Cell 25 := by decide +kernel
theorem cell26 : Cell 26 := by decide +kernel

end MultiplicationBudget.BBoxes.Box7
