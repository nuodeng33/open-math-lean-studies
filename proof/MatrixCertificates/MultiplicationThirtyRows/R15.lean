module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.IntervalBounds

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center15 : chart cp 15 = fc 15 := by decide +kernel
theorem jac15 : (chart inputJet 15).slope = ji 15 := by
  apply funext
  decide +kernel

end MultiplicationBudget.Degree30.Checks
