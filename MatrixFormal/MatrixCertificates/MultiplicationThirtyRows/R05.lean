import MatrixCertificates.MultiplicationThirtyModel
import MatrixCertificates.IntervalBounds

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center5 : chart cp 5 = fc 5 := by rfl
theorem jac5 : (chart inputJet 5).slope = ji 5 := by
  funext j; fin_cases j <;> rfl

end MultiplicationBudget.Degree30.Checks
