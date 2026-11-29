import MatrixCertificates.MultiplicationThirtyModel
import MatrixCertificates.IntervalBounds

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center26 : chart cp 26 = fc 26 := by rfl
theorem jac26 : (chart inputJet 26).slope = ji 26 := by
  funext j; fin_cases j <;> rfl

end MultiplicationBudget.Degree30.Checks
