module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.IntervalBounds

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center0 : chart cp 0 = fc 0 := by decide +kernel
theorem jac0 : (chart inputJet 0).slope = ji 0 := by
  apply funext
  decide +kernel

end MultiplicationBudget.Degree30.Checks
