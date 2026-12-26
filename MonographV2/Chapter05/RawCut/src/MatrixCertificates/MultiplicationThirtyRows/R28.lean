module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.IntervalBounds

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center28 : chart cp 28 = fc 28 := by decide +kernel
theorem jac28 : (chart inputJet 28).slope = ji 28 := by
  apply funext
  decide +kernel

end MultiplicationBudget.Degree30.Checks
