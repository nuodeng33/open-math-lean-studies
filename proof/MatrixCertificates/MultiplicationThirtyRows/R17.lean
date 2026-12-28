module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.IntervalBounds

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center17 : chart cp 17 = fc 17 := by decide +kernel
theorem jac17 : (chart inputJet 17).slope = ji 17 := by
  apply funext
  decide +kernel

end MultiplicationBudget.Degree30.Checks
