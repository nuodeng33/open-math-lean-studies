import MatrixCertificates.MultiplicationThirtyModel
import MatrixCertificates.IntervalBounds

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center20 : chart cp 20 = fc 20 := by rfl
theorem jac20 : (chart inputJet 20).slope = ji 20 := by
  funext j; fin_cases j <;> rfl

end MultiplicationBudget.Degree30.Checks
