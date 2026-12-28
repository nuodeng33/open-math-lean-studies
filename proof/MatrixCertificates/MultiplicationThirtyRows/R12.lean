module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.IntervalBounds

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center12 : chart cp 12 = fc 12 := by decide +kernel
theorem jac12 : (chart inputJet 12).slope = ji 12 := by
  apply funext
  decide +kernel

end MultiplicationBudget.Degree30.Checks
