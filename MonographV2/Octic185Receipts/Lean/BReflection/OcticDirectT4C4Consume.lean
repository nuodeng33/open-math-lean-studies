import BReflection.OcticDirectT4C4G0_1
import BReflection.OcticDirectT4C4G2_3
import BReflection.OcticDirectT4C4G4_5_6
import BReflection.OcticDirectT4C4G7_8_9_10
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT4C4B:Fin 11→ℕ:=![2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64]
def qDT4C4K:Fin 11→ℕ:=![16,16,16,16,16,16,16,15,15,14,10]
def qDT4C4M:Fin 11→ℕ:=![172770995,185836708,108574366,68939399,37778531,19361455,9022212,3800147,1381043,300261,24965]
theorem qDT4C4_checks:
    ∀ j:Fin 11,checkProductListModZero (qDT4C4B j) 10007 5 10
      (qDT4C4K j) (qDT4C4M j) (outerProductsAt j.val qDT4Pairs4)=true:=by
  intro j
  fin_cases j
  · exact qDT4C4E0_check
  · exact qDT4C4E1_check
  · exact qDT4C4E2_check
  · exact qDT4C4E3_check
  · exact qDT4C4E4_check
  · exact qDT4C4E5_check
  · exact qDT4C4E6_check
  · exact qDT4C4E7_check
  · exact qDT4C4E8_check
  · exact qDT4C4E9_check
  · exact qDT4C4E10_check
theorem qDT4C4_relation {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K):
    (∑ j:Fin 8,qDT4WVal x j*qDVVal x j 4)+
      (∑ i:Fin 10,qDT4B4Val x i*qDGVal x i)=1:=by
  have h:=outerProducts_value_zero hp 5 10 (qDirectInner x) (qDirectOuter x) qDT4Pairs4 10
    qDT4C4B qDT4C4K qDT4C4M qDT4C4_bound qDT4C4_checks
  simp only [qDT4Pairs4,outerProductsValue] at h
  rw [qDNeg_eval hp x,qDOne_eval x,neg_one_mul] at h
  norm_num [qDT4WVal,qDT4WData,qDVVal,qDVData,qDT4B4Val,qDT4B4Data,qDGVal,qDGData,Fin.sum_univ_succ]
  linear_combination h
#print axioms qDT4C4_relation
end
end MultiplicationBudget.BReflection.OcticRank
