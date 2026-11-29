import MatrixCertificates.MultiplicationThirtyModel
import MatrixCertificates.IntervalBounds

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center28 : chart cp 28 = fc 28 := by rfl
theorem jac28 : (chart inputJet 28).slope = ji 28 := by
  funext j; fin_cases j <;> rfl

end MultiplicationBudget.Degree30.Checks
