import MatrixCertificates.MultiplicationThirtyModel
import MatrixCertificates.IntervalBounds

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center0 : chart cp 0 = fc 0 := by rfl
theorem jac0 : (chart inputJet 0).slope = ji 0 := by
  funext j; fin_cases j <;> rfl

end MultiplicationBudget.Degree30.Checks
