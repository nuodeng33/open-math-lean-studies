module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.IntervalBounds

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center3 : chart cp 3 = fc 3 := by decide +kernel
theorem jac3 : (chart inputJet 3).slope = ji 3 := by
  apply funext
  decide +kernel

end MultiplicationBudget.Degree30.Checks
