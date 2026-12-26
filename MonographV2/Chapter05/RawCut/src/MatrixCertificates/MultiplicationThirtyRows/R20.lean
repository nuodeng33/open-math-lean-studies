module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.IntervalBounds

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center20 : chart cp 20 = fc 20 := by decide +kernel
theorem jac20 : (chart inputJet 20).slope = ji 20 := by
  apply funext
  decide +kernel

end MultiplicationBudget.Degree30.Checks
