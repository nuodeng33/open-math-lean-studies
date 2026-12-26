module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.IntervalBounds

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center30 : chart cp 30 = fc 30 := by decide +kernel
theorem jac30 : (chart inputJet 30).slope = ji 30 := by
  apply funext
  decide +kernel

end MultiplicationBudget.Degree30.Checks
