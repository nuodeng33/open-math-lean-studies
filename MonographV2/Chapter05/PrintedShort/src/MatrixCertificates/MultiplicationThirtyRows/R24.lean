module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.IntervalBounds

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center24 : chart cp 24 = fc 24 := by decide +kernel
theorem jac24 : (chart inputJet 24).slope = ji 24 := by
  apply funext
  decide +kernel

end MultiplicationBudget.Degree30.Checks
