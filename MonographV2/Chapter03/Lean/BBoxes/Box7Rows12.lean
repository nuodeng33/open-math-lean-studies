module
public import BBoxes.Box7Base

/-! Dyadic box 7. Each of the 33 rows is checked independently in the kernel. -/
@[expose] public section
namespace MultiplicationBudget.BBoxes.Box7
open MatrixCertificates.Dyadic MultiplicationBudget.Cubic32
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0


theorem cell12 : Cell 12 := by decide +kernel
theorem cell13 : Cell 13 := by decide +kernel
theorem cell14 : Cell 14 := by decide +kernel

end MultiplicationBudget.BBoxes.Box7
