import BReflection.OcticDirectT0C2G0_1
import BReflection.OcticDirectT0C2G2_3
import BReflection.OcticDirectT0C2G4_5_6
import BReflection.OcticDirectT0C2G7_8_9_10
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT0C2B:Fin 11→ℕ:=![2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64]
def qDT0C2K:Fin 11→ℕ:=![16,16,16,16,16,16,16,15,15,14,10]
def qDT0C2M:Fin 11→ℕ:=![178820913,178036751,96778496,62122291,33785752,17561960,8546417,3569242,1223732,371777,52327]
theorem qDT0C2_checks:
    ∀ j:Fin 11,checkProductListModZero (qDT0C2B j) 10007 5 10
      (qDT0C2K j) (qDT0C2M j) (outerProductsAt j.val qDT0Pairs2)=true:=by
  intro j
  fin_cases j
  · exact qDT0C2E0_check
  · exact qDT0C2E1_check
  · exact qDT0C2E2_check
  · exact qDT0C2E3_check
  · exact qDT0C2E4_check
  · exact qDT0C2E5_check
  · exact qDT0C2E6_check
  · exact qDT0C2E7_check
  · exact qDT0C2E8_check
  · exact qDT0C2E9_check
  · exact qDT0C2E10_check
theorem qDT0C2_relation {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K):
    (∑ j:Fin 8,qDT0WVal x j*qDVVal x j 2)+
      (∑ i:Fin 10,qDT0B2Val x i*qDGVal x i)=0:=by
  have h:=outerProducts_value_zero hp 5 10 (qDirectInner x) (qDirectOuter x) qDT0Pairs2 10
    qDT0C2B qDT0C2K qDT0C2M qDT0C2_bound qDT0C2_checks
  simp only [qDT0Pairs2,outerProductsValue] at h
  norm_num [qDT0WVal,qDT0WData,qDVVal,qDVData,qDT0B2Val,qDT0B2Data,qDGVal,qDGData,Fin.sum_univ_succ]
  linear_combination h
#print axioms qDT0C2_relation
end
end MultiplicationBudget.BReflection.OcticRank
