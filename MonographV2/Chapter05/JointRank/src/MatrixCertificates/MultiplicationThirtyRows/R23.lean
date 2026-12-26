module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.IntervalBounds

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center23 : chart cp 23 = fc 23 := by decide +kernel
theorem jac23 : (chart inputJet 23).slope = ji 23 := by
  apply funext
  decide +kernel

end MultiplicationBudget.Degree30.Checks
