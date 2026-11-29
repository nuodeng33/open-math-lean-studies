import MatrixCertificates.MultiplicationThirtyModel
import MatrixCertificates.IntervalBounds

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center8 : chart cp 8 = fc 8 := by rfl
theorem jac8 : (chart inputJet 8).slope = ji 8 := by
  funext j; fin_cases j <;> rfl

end MultiplicationBudget.Degree30.Checks
