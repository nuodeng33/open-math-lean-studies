module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.IntervalBounds

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center19 : chart cp 19 = fc 19 := by decide +kernel
theorem jac19 : (chart inputJet 19).slope = ji 19 := by
  apply funext
  decide +kernel

end MultiplicationBudget.Degree30.Checks
