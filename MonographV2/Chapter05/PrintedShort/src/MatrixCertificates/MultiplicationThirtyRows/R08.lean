module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.IntervalBounds

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center8 : chart cp 8 = fc 8 := by decide +kernel
theorem jac8 : (chart inputJet 8).slope = ji 8 := by
  apply funext
  decide +kernel

end MultiplicationBudget.Degree30.Checks
