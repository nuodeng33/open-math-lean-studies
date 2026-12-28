module

public import MatrixCertificates.Degree31BoundaryData

@[expose] public section

namespace MultiplicationBudget.Boundary31
open MatrixCertificates.Dyadic Cubic32
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0

theorem cell3 : Cell 3 := by decide +kernel
theorem cell7 : Cell 7 := by decide +kernel
theorem cell11 : Cell 11 := by decide +kernel
theorem cell15 : Cell 15 := by decide +kernel
theorem cell19 : Cell 19 := by decide +kernel
theorem cell23 : Cell 23 := by decide +kernel
theorem cell27 : Cell 27 := by decide +kernel
theorem cell31 : Cell 31 := by decide +kernel

end MultiplicationBudget.Boundary31
