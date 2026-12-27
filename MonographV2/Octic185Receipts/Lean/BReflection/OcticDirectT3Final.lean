import BReflection.OcticDirectT3C0Consume
import BReflection.OcticDirectT3C1Consume
import BReflection.OcticDirectT3C2Consume
import BReflection.OcticDirectT3C3Consume
import BReflection.OcticDirectT3C4Consume
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT3BVal {K:Type*} [CommSemiring K] (x:ℕ→K):Fin 5→Fin 10→K:=![qDT3B0Val x,qDT3B1Val x,qDT3B2Val x,qDT3B3Val x,qDT3B4Val x]
theorem qDT3_zero {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K)
    (h:∀ raw∈qDirectOrig,evalSPoly 11 x (unpackSPoly 512 raw)=0):
    octDirection x 3=0:=by
  apply direction_zero_of_columns (qDVVal x) (qDGVal x) (fun i=>octDirection x i.val)
    (qDT3WVal x) (qDT3BVal x) 3 (qDV_zero x h) (qDG_zero hp x h)
  intro i
  fin_cases i
  · exact qDT3C0_relation hp x
  · exact qDT3C1_relation hp x
  · exact qDT3C2_relation hp x
  · exact qDT3C3_relation hp x
  · exact qDT3C4_relation hp x
#print axioms qDT3_zero
end
end MultiplicationBudget.BReflection.OcticRank
