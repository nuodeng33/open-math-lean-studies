import MatrixCertificates.MultiplicationThirtyModel
import MatrixCertificates.IntervalBounds

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center7 : chart cp 7 = fc 7 := by rfl
theorem jac7 : (chart inputJet 7).slope = ji 7 := by
  funext j; fin_cases j <;> rfl

end MultiplicationBudget.Degree30.Checks
