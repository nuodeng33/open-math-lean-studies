module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.IntervalBounds

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center1 : chart cp 1 = fc 1 := by decide +kernel
theorem jac1 : (chart inputJet 1).slope = ji 1 := by
  apply funext
  decide +kernel

end MultiplicationBudget.Degree30.Checks
