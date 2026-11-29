import MatrixCertificates.MultiplicationThirtyModel
import MatrixCertificates.IntervalBounds

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center10 : chart cp 10 = fc 10 := by rfl
theorem jac10 : (chart inputJet 10).slope = ji 10 := by
  funext j; fin_cases j <;> rfl

end MultiplicationBudget.Degree30.Checks
