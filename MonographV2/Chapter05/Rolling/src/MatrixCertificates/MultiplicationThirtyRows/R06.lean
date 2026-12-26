module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.IntervalBounds

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center6 : chart cp 6 = fc 6 := by decide +kernel
theorem jac6 : (chart inputJet 6).slope = ji 6 := by
  apply funext
  decide +kernel

end MultiplicationBudget.Degree30.Checks
