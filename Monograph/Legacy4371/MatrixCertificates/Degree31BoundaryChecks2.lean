module

public import MatrixCertificates.Degree31BoundaryData

@[expose] public section

namespace MultiplicationBudget.Boundary31
open MatrixCertificates.Dyadic Cubic32
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0

theorem cell2 : Cell 2 := by decide +kernel
theorem cell6 : Cell 6 := by decide +kernel
theorem cell10 : Cell 10 := by decide +kernel
theorem cell14 : Cell 14 := by decide +kernel
theorem cell18 : Cell 18 := by decide +kernel
theorem cell22 : Cell 22 := by decide +kernel
theorem cell26 : Cell 26 := by decide +kernel
theorem cell30 : Cell 30 := by decide +kernel

end MultiplicationBudget.Boundary31
