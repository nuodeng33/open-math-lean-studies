module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.IntervalBounds

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center5 : chart cp 5 = fc 5 := by decide +kernel
theorem jac5 : (chart inputJet 5).slope = ji 5 := by
  apply funext
  decide +kernel

end MultiplicationBudget.Degree30.Checks
