module
public import BBoxes.Box3Base

/-! Dyadic box 3. Each of the 33 rows is checked independently in the kernel. -/
@[expose] public section
namespace MultiplicationBudget.BBoxes.Box3
open MatrixCertificates.Dyadic MultiplicationBudget.Cubic32
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0


theorem cell18 : Cell 18 := by decide +kernel
theorem cell19 : Cell 19 := by decide +kernel
theorem cell20 : Cell 20 := by decide +kernel

end MultiplicationBudget.BBoxes.Box3
