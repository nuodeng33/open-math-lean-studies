import MatrixCertificates.MultiplicationThirtyModel
import MatrixCertificates.IntervalBounds

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center24 : chart cp 24 = fc 24 := by rfl
theorem jac24 : (chart inputJet 24).slope = ji 24 := by
  funext j; fin_cases j <;> rfl

end MultiplicationBudget.Degree30.Checks
