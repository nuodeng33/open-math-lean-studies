import MatrixCertificates.MultiplicationThirtyModel
import MatrixCertificates.IntervalBounds

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center12 : chart cp 12 = fc 12 := by rfl
theorem jac12 : (chart inputJet 12).slope = ji 12 := by
  funext j; fin_cases j <;> rfl

end MultiplicationBudget.Degree30.Checks
