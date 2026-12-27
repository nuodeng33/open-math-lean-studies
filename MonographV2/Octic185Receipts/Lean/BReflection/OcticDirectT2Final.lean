import BReflection.OcticDirectT2C0Consume
import BReflection.OcticDirectT2C1Consume
import BReflection.OcticDirectT2C2Consume
import BReflection.OcticDirectT2C3Consume
import BReflection.OcticDirectT2C4Consume
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT2BVal {K:Type*} [CommSemiring K] (x:ℕ→K):Fin 5→Fin 10→K:=![qDT2B0Val x,qDT2B1Val x,qDT2B2Val x,qDT2B3Val x,qDT2B4Val x]
theorem qDT2_zero {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K)
    (h:∀ raw∈qDirectOrig,evalSPoly 11 x (unpackSPoly 512 raw)=0):
    octDirection x 2=0:=by
  apply direction_zero_of_columns (qDVVal x) (qDGVal x) (fun i=>octDirection x i.val)
    (qDT2WVal x) (qDT2BVal x) 2 (qDV_zero x h) (qDG_zero hp x h)
  intro i
  fin_cases i
  · exact qDT2C0_relation hp x
  · exact qDT2C1_relation hp x
  · exact qDT2C2_relation hp x
  · exact qDT2C3_relation hp x
  · exact qDT2C4_relation hp x
#print axioms qDT2_zero
end
end MultiplicationBudget.BReflection.OcticRank
