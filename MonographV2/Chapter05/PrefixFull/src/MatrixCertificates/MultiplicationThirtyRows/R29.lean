module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.IntervalBounds

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center29 : chart cp 29 = fc 29 := by decide +kernel
theorem jac29 : (chart inputJet 29).slope = ji 29 := by
  apply funext
  decide +kernel

end MultiplicationBudget.Degree30.Checks
