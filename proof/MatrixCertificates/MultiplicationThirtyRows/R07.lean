module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.IntervalBounds

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center7 : chart cp 7 = fc 7 := by decide +kernel
theorem jac7 : (chart inputJet 7).slope = ji 7 := by
  apply funext
  decide +kernel

end MultiplicationBudget.Degree30.Checks
