import MatrixCertificates.MultiplicationThirtyModel
import MatrixCertificates.IntervalBounds

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center2 : chart cp 2 = fc 2 := by rfl
theorem jac2 : (chart inputJet 2).slope = ji 2 := by
  funext j; fin_cases j <;> rfl

end MultiplicationBudget.Degree30.Checks
