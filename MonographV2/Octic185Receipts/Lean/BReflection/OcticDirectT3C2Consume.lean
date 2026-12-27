import BReflection.OcticDirectT3C2G0_1
import BReflection.OcticDirectT3C2G2_3
import BReflection.OcticDirectT3C2G4_5_6
import BReflection.OcticDirectT3C2G7_8_9_10
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT3C2B:Fin 11→ℕ:=![2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64]
def qDT3C2K:Fin 11→ℕ:=![16,16,16,16,16,16,16,15,15,14,10]
def qDT3C2M:Fin 11→ℕ:=![178586212,181903699,98320631,62479682,34722563,18235881,8558850,3646677,1397776,327974,59224]
theorem qDT3C2_checks:
    ∀ j:Fin 11,checkProductListModZero (qDT3C2B j) 10007 5 10
      (qDT3C2K j) (qDT3C2M j) (outerProductsAt j.val qDT3Pairs2)=true:=by
  intro j
  fin_cases j
  · exact qDT3C2E0_check
  · exact qDT3C2E1_check
  · exact qDT3C2E2_check
  · exact qDT3C2E3_check
  · exact qDT3C2E4_check
  · exact qDT3C2E5_check
  · exact qDT3C2E6_check
  · exact qDT3C2E7_check
  · exact qDT3C2E8_check
  · exact qDT3C2E9_check
  · exact qDT3C2E10_check
theorem qDT3C2_relation {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K):
    (∑ j:Fin 8,qDT3WVal x j*qDVVal x j 2)+
      (∑ i:Fin 10,qDT3B2Val x i*qDGVal x i)=0:=by
  have h:=outerProducts_value_zero hp 5 10 (qDirectInner x) (qDirectOuter x) qDT3Pairs2 10
    qDT3C2B qDT3C2K qDT3C2M qDT3C2_bound qDT3C2_checks
  simp only [qDT3Pairs2,outerProductsValue] at h
  norm_num [qDT3WVal,qDT3WData,qDVVal,qDVData,qDT3B2Val,qDT3B2Data,qDGVal,qDGData,Fin.sum_univ_succ]
  linear_combination h
#print axioms qDT3C2_relation
end
end MultiplicationBudget.BReflection.OcticRank
