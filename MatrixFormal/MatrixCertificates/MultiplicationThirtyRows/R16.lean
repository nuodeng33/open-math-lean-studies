import MatrixCertificates.MultiplicationThirtyModel
import MatrixCertificates.IntervalBounds

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center16 : chart cp 16 = fc 16 := by rfl
theorem jac16 : (chart inputJet 16).slope = ji 16 := by
  funext j; fin_cases j <;> rfl

end MultiplicationBudget.Degree30.Checks
