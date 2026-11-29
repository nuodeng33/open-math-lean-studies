import MatrixCertificates.MultiplicationThirtyModel
import MatrixCertificates.IntervalBounds

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center30 : chart cp 30 = fc 30 := by rfl
theorem jac30 : (chart inputJet 30).slope = ji 30 := by
  funext j; fin_cases j <;> rfl

end MultiplicationBudget.Degree30.Checks
