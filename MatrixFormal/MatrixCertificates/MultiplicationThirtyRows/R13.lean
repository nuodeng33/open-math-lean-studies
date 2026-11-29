import MatrixCertificates.MultiplicationThirtyModel
import MatrixCertificates.IntervalBounds

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center13 : chart cp 13 = fc 13 := by rfl
theorem jac13 : (chart inputJet 13).slope = ji 13 := by
  funext j; fin_cases j <;> rfl

end MultiplicationBudget.Degree30.Checks
