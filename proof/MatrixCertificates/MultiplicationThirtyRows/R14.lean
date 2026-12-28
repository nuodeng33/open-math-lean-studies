module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.IntervalBounds

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center14 : chart cp 14 = fc 14 := by decide +kernel
theorem jac14 : (chart inputJet 14).slope = ji 14 := by
  apply funext
  decide +kernel

end MultiplicationBudget.Degree30.Checks
