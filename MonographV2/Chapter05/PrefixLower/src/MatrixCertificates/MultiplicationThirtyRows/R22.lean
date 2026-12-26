module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.IntervalBounds

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center22 : chart cp 22 = fc 22 := by decide +kernel
theorem jac22 : (chart inputJet 22).slope = ji 22 := by
  apply funext
  decide +kernel

end MultiplicationBudget.Degree30.Checks
