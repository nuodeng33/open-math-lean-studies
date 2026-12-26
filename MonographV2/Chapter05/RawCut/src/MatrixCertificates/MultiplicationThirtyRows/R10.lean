module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.IntervalBounds

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center10 : chart cp 10 = fc 10 := by decide +kernel
theorem jac10 : (chart inputJet 10).slope = ji 10 := by
  apply funext
  decide +kernel

end MultiplicationBudget.Degree30.Checks
