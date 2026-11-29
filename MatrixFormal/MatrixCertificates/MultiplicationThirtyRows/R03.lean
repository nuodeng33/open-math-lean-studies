import MatrixCertificates.MultiplicationThirtyModel
import MatrixCertificates.IntervalBounds

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center3 : chart cp 3 = fc 3 := by rfl
theorem jac3 : (chart inputJet 3).slope = ji 3 := by
  funext j; fin_cases j <;> rfl

end MultiplicationBudget.Degree30.Checks
