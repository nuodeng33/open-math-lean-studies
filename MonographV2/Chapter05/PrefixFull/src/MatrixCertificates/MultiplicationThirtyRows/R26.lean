module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.IntervalBounds

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center26 : chart cp 26 = fc 26 := by decide +kernel
theorem jac26 : (chart inputJet 26).slope = ji 26 := by
  apply funext
  decide +kernel

end MultiplicationBudget.Degree30.Checks
