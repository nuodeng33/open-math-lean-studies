import BReflection.OcticDirectT4C0Consume
import BReflection.OcticDirectT4C1Consume
import BReflection.OcticDirectT4C2Consume
import BReflection.OcticDirectT4C3Consume
import BReflection.OcticDirectT4C4Consume
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT4BVal {K:Type*} [CommSemiring K] (x:ℕ→K):Fin 5→Fin 10→K:=![qDT4B0Val x,qDT4B1Val x,qDT4B2Val x,qDT4B3Val x,qDT4B4Val x]
theorem qDT4_zero {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K)
    (h:∀ raw∈qDirectOrig,evalSPoly 11 x (unpackSPoly 512 raw)=0):
    octDirection x 4=0:=by
  apply direction_zero_of_columns (qDVVal x) (qDGVal x) (fun i=>octDirection x i.val)
    (qDT4WVal x) (qDT4BVal x) 4 (qDV_zero x h) (qDG_zero hp x h)
  intro i
  fin_cases i
  · exact qDT4C0_relation hp x
  · exact qDT4C1_relation hp x
  · exact qDT4C2_relation hp x
  · exact qDT4C3_relation hp x
  · exact qDT4C4_relation hp x
#print axioms qDT4_zero
end
end MultiplicationBudget.BReflection.OcticRank
