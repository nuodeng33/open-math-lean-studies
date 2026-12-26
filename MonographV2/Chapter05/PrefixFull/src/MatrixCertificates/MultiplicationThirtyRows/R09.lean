module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.IntervalBounds

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center9 : chart cp 9 = fc 9 := by decide +kernel
theorem jac9 : (chart inputJet 9).slope = ji 9 := by
  apply funext
  decide +kernel

end MultiplicationBudget.Degree30.Checks
