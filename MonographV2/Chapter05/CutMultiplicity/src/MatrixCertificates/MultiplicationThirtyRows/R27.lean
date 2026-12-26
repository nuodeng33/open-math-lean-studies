module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.IntervalBounds

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center27 : chart cp 27 = fc 27 := by decide +kernel
theorem jac27 : (chart inputJet 27).slope = ji 27 := by
  apply funext
  decide +kernel

end MultiplicationBudget.Degree30.Checks
