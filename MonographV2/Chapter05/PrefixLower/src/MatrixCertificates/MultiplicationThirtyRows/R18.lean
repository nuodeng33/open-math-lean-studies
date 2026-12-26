module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.IntervalBounds

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center18 : chart cp 18 = fc 18 := by decide +kernel
theorem jac18 : (chart inputJet 18).slope = ji 18 := by
  apply funext
  decide +kernel

end MultiplicationBudget.Degree30.Checks
