import MatrixCertificates.MultiplicationThirtyModel
import MatrixCertificates.IntervalBounds

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center23 : chart cp 23 = fc 23 := by rfl
theorem jac23 : (chart inputJet 23).slope = ji 23 := by
  funext j; fin_cases j <;> rfl

end MultiplicationBudget.Degree30.Checks
