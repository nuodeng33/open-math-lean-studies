import BReflection.OcticDirectT3C0G0_1
import BReflection.OcticDirectT3C0G2_3
import BReflection.OcticDirectT3C0G4_5_6
import BReflection.OcticDirectT3C0G7_8_9_10_11
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT3C0B:Fin 12→ℕ:=![2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64]
def qDT3C0K:Fin 12→ℕ:=![17,16,16,16,16,16,16,16,15,15,14,10]
def qDT3C0M:Fin 12→ℕ:=![287170032,331290383,205118556,136625688,79431005,42460281,22289950,10527312,4117149,1384316,304275,17108]
theorem qDT3C0_checks:
    ∀ j:Fin 12,checkProductListModZero (qDT3C0B j) 10007 5 10
      (qDT3C0K j) (qDT3C0M j) (outerProductsAt j.val qDT3Pairs0)=true:=by
  intro j
  fin_cases j
  · exact qDT3C0E0_check
  · exact qDT3C0E1_check
  · exact qDT3C0E2_check
  · exact qDT3C0E3_check
  · exact qDT3C0E4_check
  · exact qDT3C0E5_check
  · exact qDT3C0E6_check
  · exact qDT3C0E7_check
  · exact qDT3C0E8_check
  · exact qDT3C0E9_check
  · exact qDT3C0E10_check
  · exact qDT3C0E11_check
theorem qDT3C0_relation {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K):
    (∑ j:Fin 8,qDT3WVal x j*qDVVal x j 0)+
      (∑ i:Fin 10,qDT3B0Val x i*qDGVal x i)=0:=by
  have h:=outerProducts_value_zero hp 5 10 (qDirectInner x) (qDirectOuter x) qDT3Pairs0 11
    qDT3C0B qDT3C0K qDT3C0M qDT3C0_bound qDT3C0_checks
  simp only [qDT3Pairs0,outerProductsValue] at h
  norm_num [qDT3WVal,qDT3WData,qDVVal,qDVData,qDT3B0Val,qDT3B0Data,qDGVal,qDGData,Fin.sum_univ_succ]
  linear_combination h
#print axioms qDT3C0_relation
end
end MultiplicationBudget.BReflection.OcticRank
