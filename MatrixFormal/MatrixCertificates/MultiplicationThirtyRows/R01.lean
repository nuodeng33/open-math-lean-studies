import MatrixCertificates.MultiplicationThirtyModel
import MatrixCertificates.IntervalBounds

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center1 : chart cp 1 = fc 1 := by rfl
theorem jac1 : (chart inputJet 1).slope = ji 1 := by
  funext j; fin_cases j <;> rfl

end MultiplicationBudget.Degree30.Checks
