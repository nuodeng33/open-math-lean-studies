module
public import BBoxes.Box3Base

/-! Dyadic box 3. Each of the 33 rows is checked independently in the kernel. -/
@[expose] public section
namespace MultiplicationBudget.BBoxes.Box3
open MatrixCertificates.Dyadic MultiplicationBudget.Cubic32
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0


theorem cell3 : Cell 3 := by decide +kernel
theorem cell4 : Cell 4 := by decide +kernel
theorem cell5 : Cell 5 := by decide +kernel

end MultiplicationBudget.BBoxes.Box3
