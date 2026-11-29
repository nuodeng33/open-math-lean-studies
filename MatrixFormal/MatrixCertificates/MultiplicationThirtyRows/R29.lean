import MatrixCertificates.MultiplicationThirtyModel
import MatrixCertificates.IntervalBounds

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center29 : chart cp 29 = fc 29 := by rfl
theorem jac29 : (chart inputJet 29).slope = ji 29 := by
  funext j; fin_cases j <;> rfl

end MultiplicationBudget.Degree30.Checks
