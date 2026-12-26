module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.IntervalBounds

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center21 : chart cp 21 = fc 21 := by decide +kernel
theorem jac21 : (chart inputJet 21).slope = ji 21 := by
  apply funext
  decide +kernel

end MultiplicationBudget.Degree30.Checks
