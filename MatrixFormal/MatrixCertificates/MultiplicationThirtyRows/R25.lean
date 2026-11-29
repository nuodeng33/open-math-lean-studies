import MatrixCertificates.MultiplicationThirtyModel
import MatrixCertificates.IntervalBounds

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center25 : chart cp 25 = fc 25 := by rfl
theorem jac25 : (chart inputJet 25).slope = ji 25 := by
  funext j; fin_cases j <;> rfl

end MultiplicationBudget.Degree30.Checks
