import MatrixCertificates.MultiplicationThirtyModel
import MatrixCertificates.IntervalBounds

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center14 : chart cp 14 = fc 14 := by rfl
theorem jac14 : (chart inputJet 14).slope = ji 14 := by
  funext j; fin_cases j <;> rfl

end MultiplicationBudget.Degree30.Checks
