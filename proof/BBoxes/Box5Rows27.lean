module
public import BBoxes.Box5Base

/-! Dyadic box 5. Each of the 33 rows is checked independently in the kernel. -/
@[expose] public section
namespace MultiplicationBudget.BBoxes.Box5
open MatrixCertificates.Dyadic MultiplicationBudget.Cubic32
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0


theorem cell27 : Cell 27 := by decide +kernel
theorem cell28 : Cell 28 := by decide +kernel
theorem cell29 : Cell 29 := by decide +kernel

end MultiplicationBudget.BBoxes.Box5
