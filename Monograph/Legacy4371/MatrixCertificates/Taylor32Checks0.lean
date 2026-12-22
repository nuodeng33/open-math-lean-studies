module

public import MatrixCertificates.Taylor32Data

@[expose] public section

namespace MultiplicationBudget.Taylor32
open MatrixCertificates.Dyadic Cubic32
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0

theorem centerList : chartList (cp box) = List.ofFn fc := by decide +kernel

theorem cell0 : Cell 0 := by decide +kernel
theorem cell4 : Cell 4 := by decide +kernel
theorem cell8 : Cell 8 := by decide +kernel
theorem cell12 : Cell 12 := by decide +kernel
theorem cell16 : Cell 16 := by decide +kernel
theorem cell20 : Cell 20 := by decide +kernel
theorem cell24 : Cell 24 := by decide +kernel
theorem cell28 : Cell 28 := by decide +kernel
theorem cell32 : Cell 32 := by decide +kernel

end MultiplicationBudget.Taylor32
