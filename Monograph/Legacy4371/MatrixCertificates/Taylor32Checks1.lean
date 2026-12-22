module

public import MatrixCertificates.Taylor32Data

@[expose] public section

namespace MultiplicationBudget.Taylor32
open MatrixCertificates.Dyadic Cubic32
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0

theorem cell1 : Cell 1 := by decide +kernel
theorem cell5 : Cell 5 := by decide +kernel
theorem cell9 : Cell 9 := by decide +kernel
theorem cell13 : Cell 13 := by decide +kernel
theorem cell17 : Cell 17 := by decide +kernel
theorem cell21 : Cell 21 := by decide +kernel
theorem cell25 : Cell 25 := by decide +kernel
theorem cell29 : Cell 29 := by decide +kernel

end MultiplicationBudget.Taylor32
