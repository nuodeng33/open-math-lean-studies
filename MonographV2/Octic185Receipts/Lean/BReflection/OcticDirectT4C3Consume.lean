import BReflection.OcticDirectT4C3G0_1
import BReflection.OcticDirectT4C3G2_3
import BReflection.OcticDirectT4C3G4_5_6
import BReflection.OcticDirectT4C3G7_8_9_10_11
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT4C3B:Fin 12→ℕ:=![2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64]
def qDT4C3K:Fin 12→ℕ:=![17,16,16,16,16,16,16,16,15,15,14,10]
def qDT4C3M:Fin 12→ℕ:=![200791021,255743419,173350811,113945934,66304549,34826497,17092118,7713115,3054987,1015207,246144,21587]
theorem qDT4C3_checks:
    ∀ j:Fin 12,checkProductListModZero (qDT4C3B j) 10007 5 10
      (qDT4C3K j) (qDT4C3M j) (outerProductsAt j.val qDT4Pairs3)=true:=by
  intro j
  fin_cases j
  · exact qDT4C3E0_check
  · exact qDT4C3E1_check
  · exact qDT4C3E2_check
  · exact qDT4C3E3_check
  · exact qDT4C3E4_check
  · exact qDT4C3E5_check
  · exact qDT4C3E6_check
  · exact qDT4C3E7_check
  · exact qDT4C3E8_check
  · exact qDT4C3E9_check
  · exact qDT4C3E10_check
  · exact qDT4C3E11_check
theorem qDT4C3_relation {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K):
    (∑ j:Fin 8,qDT4WVal x j*qDVVal x j 3)+
      (∑ i:Fin 10,qDT4B3Val x i*qDGVal x i)=0:=by
  have h:=outerProducts_value_zero hp 5 10 (qDirectInner x) (qDirectOuter x) qDT4Pairs3 11
    qDT4C3B qDT4C3K qDT4C3M qDT4C3_bound qDT4C3_checks
  simp only [qDT4Pairs3,outerProductsValue] at h
  norm_num [qDT4WVal,qDT4WData,qDVVal,qDVData,qDT4B3Val,qDT4B3Data,qDGVal,qDGData,Fin.sum_univ_succ]
  linear_combination h
#print axioms qDT4C3_relation
end
end MultiplicationBudget.BReflection.OcticRank
