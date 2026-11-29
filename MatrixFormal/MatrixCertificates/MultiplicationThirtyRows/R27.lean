import MatrixCertificates.MultiplicationThirtyModel
import MatrixCertificates.IntervalBounds

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center27 : chart cp 27 = fc 27 := by rfl
theorem jac27 : (chart inputJet 27).slope = ji 27 := by
  funext j; fin_cases j <;> rfl

end MultiplicationBudget.Degree30.Checks
