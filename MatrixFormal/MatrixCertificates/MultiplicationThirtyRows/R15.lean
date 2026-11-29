import MatrixCertificates.MultiplicationThirtyModel
import MatrixCertificates.IntervalBounds

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center15 : chart cp 15 = fc 15 := by rfl
theorem jac15 : (chart inputJet 15).slope = ji 15 := by
  funext j; fin_cases j <;> rfl

end MultiplicationBudget.Degree30.Checks
