module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.IntervalBounds

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center4 : chart cp 4 = fc 4 := by decide +kernel
theorem jac4 : (chart inputJet 4).slope = ji 4 := by
  apply funext
  decide +kernel

end MultiplicationBudget.Degree30.Checks
