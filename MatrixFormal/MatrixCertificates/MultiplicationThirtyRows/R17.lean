import MatrixCertificates.MultiplicationThirtyModel
import MatrixCertificates.IntervalBounds

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center17 : chart cp 17 = fc 17 := by rfl
theorem jac17 : (chart inputJet 17).slope = ji 17 := by
  funext j; fin_cases j <;> rfl

end MultiplicationBudget.Degree30.Checks
