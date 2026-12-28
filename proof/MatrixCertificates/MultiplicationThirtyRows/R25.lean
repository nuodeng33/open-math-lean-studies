module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.IntervalBounds

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center25 : chart cp 25 = fc 25 := by decide +kernel
theorem jac25 : (chart inputJet 25).slope = ji 25 := by
  apply funext
  decide +kernel

end MultiplicationBudget.Degree30.Checks
