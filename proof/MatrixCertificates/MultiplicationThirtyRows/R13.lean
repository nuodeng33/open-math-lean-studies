module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.IntervalBounds

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center13 : chart cp 13 = fc 13 := by decide +kernel
theorem jac13 : (chart inputJet 13).slope = ji 13 := by
  apply funext
  decide +kernel

end MultiplicationBudget.Degree30.Checks
