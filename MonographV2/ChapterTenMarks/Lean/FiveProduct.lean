import FiveData
import PertRows
namespace Perturbed.Five
open Chapter10.SevenMarkRationalCertificate
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000 in
theorem coefficientProduct (i : Fin 6) (j : Fin 5) :
    dot Tab.normalCoef K i j = entry A i j := by
  fin_cases i <;> revert j <;> decide +kernel
#print axioms coefficientProduct
end Perturbed.Five
