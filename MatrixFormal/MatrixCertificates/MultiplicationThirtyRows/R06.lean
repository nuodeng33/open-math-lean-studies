import MatrixCertificates.MultiplicationThirtyModel
import MatrixCertificates.IntervalBounds

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center6 : chart cp 6 = fc 6 := by rfl
theorem jac6 : (chart inputJet 6).slope = ji 6 := by
  funext j; fin_cases j <;> rfl

end MultiplicationBudget.Degree30.Checks
