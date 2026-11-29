import MatrixCertificates.MultiplicationThirtyModel
import MatrixCertificates.IntervalBounds

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center21 : chart cp 21 = fc 21 := by rfl
theorem jac21 : (chart inputJet 21).slope = ji 21 := by
  funext j; fin_cases j <;> rfl

end MultiplicationBudget.Degree30.Checks
