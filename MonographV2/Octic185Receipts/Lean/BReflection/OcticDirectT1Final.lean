import BReflection.OcticDirectT1C0Consume
import BReflection.OcticDirectT1C1Consume
import BReflection.OcticDirectT1C2Consume
import BReflection.OcticDirectT1C3Consume
import BReflection.OcticDirectT1C4Consume
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT1BVal {K:Type*} [CommSemiring K] (x:ℕ→K):Fin 5→Fin 10→K:=![qDT1B0Val x,qDT1B1Val x,qDT1B2Val x,qDT1B3Val x,qDT1B4Val x]
theorem qDT1_zero {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K)
    (h:∀ raw∈qDirectOrig,evalSPoly 11 x (unpackSPoly 512 raw)=0):
    octDirection x 1=0:=by
  apply direction_zero_of_columns (qDVVal x) (qDGVal x) (fun i=>octDirection x i.val)
    (qDT1WVal x) (qDT1BVal x) 1 (qDV_zero x h) (qDG_zero hp x h)
  intro i
  fin_cases i
  · exact qDT1C0_relation hp x
  · exact qDT1C1_relation hp x
  · exact qDT1C2_relation hp x
  · exact qDT1C3_relation hp x
  · exact qDT1C4_relation hp x
#print axioms qDT1_zero
end
end MultiplicationBudget.BReflection.OcticRank
