module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.IntervalBounds

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center11 : chart cp 11 = fc 11 := by decide +kernel
theorem jac11 : (chart inputJet 11).slope = ji 11 := by
  apply funext
  decide +kernel

end MultiplicationBudget.Degree30.Checks
