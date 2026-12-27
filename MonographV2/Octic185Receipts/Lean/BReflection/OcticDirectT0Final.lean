import BReflection.OcticDirectT0C0Consume
import BReflection.OcticDirectT0C1Consume
import BReflection.OcticDirectT0C2Consume
import BReflection.OcticDirectT0C3Consume
import BReflection.OcticDirectT0C4Consume
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT0BVal {K:Type*} [CommSemiring K] (x:ℕ→K):Fin 5→Fin 10→K:=![qDT0B0Val x,qDT0B1Val x,qDT0B2Val x,qDT0B3Val x,qDT0B4Val x]
theorem qDT0_zero {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K)
    (h:∀ raw∈qDirectOrig,evalSPoly 11 x (unpackSPoly 512 raw)=0):
    octDirection x 0=0:=by
  apply direction_zero_of_columns (qDVVal x) (qDGVal x) (fun i=>octDirection x i.val)
    (qDT0WVal x) (qDT0BVal x) 0 (qDV_zero x h) (qDG_zero hp x h)
  intro i
  fin_cases i
  · exact qDT0C0_relation hp x
  · exact qDT0C1_relation hp x
  · exact qDT0C2_relation hp x
  · exact qDT0C3_relation hp x
  · exact qDT0C4_relation hp x
#print axioms qDT0_zero
end
end MultiplicationBudget.BReflection.OcticRank
