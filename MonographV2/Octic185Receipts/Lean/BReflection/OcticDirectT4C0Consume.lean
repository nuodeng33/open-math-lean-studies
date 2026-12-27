import BReflection.OcticDirectT4C0G0_1
import BReflection.OcticDirectT4C0G2_3
import BReflection.OcticDirectT4C0G4_5_6
import BReflection.OcticDirectT4C0G7_8_9_10_11
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT4C0B:Fin 12→ℕ:=![2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64]
def qDT4C0K:Fin 12→ℕ:=![17,16,16,16,16,16,16,16,15,15,14,10]
def qDT4C0M:Fin 12→ℕ:=![276912083,325674366,201403551,135095283,78494770,43282307,22233290,10344566,4386544,1370061,236906,17082]
theorem qDT4C0_checks:
    ∀ j:Fin 12,checkProductListModZero (qDT4C0B j) 10007 5 10
      (qDT4C0K j) (qDT4C0M j) (outerProductsAt j.val qDT4Pairs0)=true:=by
  intro j
  fin_cases j
  · exact qDT4C0E0_check
  · exact qDT4C0E1_check
  · exact qDT4C0E2_check
  · exact qDT4C0E3_check
  · exact qDT4C0E4_check
  · exact qDT4C0E5_check
  · exact qDT4C0E6_check
  · exact qDT4C0E7_check
  · exact qDT4C0E8_check
  · exact qDT4C0E9_check
  · exact qDT4C0E10_check
  · exact qDT4C0E11_check
theorem qDT4C0_relation {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K):
    (∑ j:Fin 8,qDT4WVal x j*qDVVal x j 0)+
      (∑ i:Fin 10,qDT4B0Val x i*qDGVal x i)=0:=by
  have h:=outerProducts_value_zero hp 5 10 (qDirectInner x) (qDirectOuter x) qDT4Pairs0 11
    qDT4C0B qDT4C0K qDT4C0M qDT4C0_bound qDT4C0_checks
  simp only [qDT4Pairs0,outerProductsValue] at h
  norm_num [qDT4WVal,qDT4WData,qDVVal,qDVData,qDT4B0Val,qDT4B0Data,qDGVal,qDGData,Fin.sum_univ_succ]
  linear_combination h
#print axioms qDT4C0_relation
end
end MultiplicationBudget.BReflection.OcticRank
