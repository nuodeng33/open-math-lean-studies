module
public import BBoxes.Box0Base

/-! Dyadic box 0. Each of the 33 rows is checked independently in the kernel. -/
@[expose] public section
namespace MultiplicationBudget.BBoxes.Box0
open MatrixCertificates.Dyadic MultiplicationBudget.Cubic32
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0


theorem cell15 : Cell 15 := by decide +kernel
theorem cell16 : Cell 16 := by decide +kernel
theorem cell17 : Cell 17 := by decide +kernel

end MultiplicationBudget.BBoxes.Box0
