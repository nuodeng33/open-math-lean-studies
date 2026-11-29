import MatrixCertificates.MultiplicationThirtyModel
import MatrixCertificates.IntervalBounds

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center18 : chart cp 18 = fc 18 := by rfl
theorem jac18 : (chart inputJet 18).slope = ji 18 := by
  funext j; fin_cases j <;> rfl

end MultiplicationBudget.Degree30.Checks
