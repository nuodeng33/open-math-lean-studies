import MatrixCertificates.MultiplicationThirtyModel
import MatrixCertificates.IntervalBounds

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center4 : chart cp 4 = fc 4 := by rfl
theorem jac4 : (chart inputJet 4).slope = ji 4 := by
  funext j; fin_cases j <;> rfl

end MultiplicationBudget.Degree30.Checks
