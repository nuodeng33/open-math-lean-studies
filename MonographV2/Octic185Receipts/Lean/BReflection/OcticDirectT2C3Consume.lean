import BReflection.OcticDirectT2C3G0_1
import BReflection.OcticDirectT2C3G2_3
import BReflection.OcticDirectT2C3G4_5_6
import BReflection.OcticDirectT2C3G7_8_9_10_11
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT2C3B:Fin 12→ℕ:=![2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64]
def qDT2C3K:Fin 12→ℕ:=![17,16,16,16,16,16,16,16,15,15,14,10]
def qDT2C3M:Fin 12→ℕ:=![199574719,255384659,173139141,115197124,65923944,34275497,16283483,7046001,2664297,938471,222663,18046]
theorem qDT2C3_checks:
    ∀ j:Fin 12,checkProductListModZero (qDT2C3B j) 10007 5 10
      (qDT2C3K j) (qDT2C3M j) (outerProductsAt j.val qDT2Pairs3)=true:=by
  intro j
  fin_cases j
  · exact qDT2C3E0_check
  · exact qDT2C3E1_check
  · exact qDT2C3E2_check
  · exact qDT2C3E3_check
  · exact qDT2C3E4_check
  · exact qDT2C3E5_check
  · exact qDT2C3E6_check
  · exact qDT2C3E7_check
  · exact qDT2C3E8_check
  · exact qDT2C3E9_check
  · exact qDT2C3E10_check
  · exact qDT2C3E11_check
theorem qDT2C3_relation {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K):
    (∑ j:Fin 8,qDT2WVal x j*qDVVal x j 3)+
      (∑ i:Fin 10,qDT2B3Val x i*qDGVal x i)=0:=by
  have h:=outerProducts_value_zero hp 5 10 (qDirectInner x) (qDirectOuter x) qDT2Pairs3 11
    qDT2C3B qDT2C3K qDT2C3M qDT2C3_bound qDT2C3_checks
  simp only [qDT2Pairs3,outerProductsValue] at h
  norm_num [qDT2WVal,qDT2WData,qDVVal,qDVData,qDT2B3Val,qDT2B3Data,qDGVal,qDGData,Fin.sum_univ_succ]
  linear_combination h
#print axioms qDT2C3_relation
end
end MultiplicationBudget.BReflection.OcticRank
