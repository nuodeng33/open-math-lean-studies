import BReflection.OcticDirectT2C2G0_1
import BReflection.OcticDirectT2C2G2_3
import BReflection.OcticDirectT2C2G4_5_6
import BReflection.OcticDirectT2C2G7_8_9_10
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT2C2B:Fin 11→ℕ:=![2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64]
def qDT2C2K:Fin 11→ℕ:=![16,16,16,16,16,16,16,15,15,14,10]
def qDT2C2M:Fin 11→ℕ:=![177660421,179277805,95814520,60904242,33779050,18280025,8732312,3651080,1322685,390198,37644]
theorem qDT2C2_checks:
    ∀ j:Fin 11,checkProductListModZero (qDT2C2B j) 10007 5 10
      (qDT2C2K j) (qDT2C2M j) (outerProductsAt j.val qDT2Pairs2)=true:=by
  intro j
  fin_cases j
  · exact qDT2C2E0_check
  · exact qDT2C2E1_check
  · exact qDT2C2E2_check
  · exact qDT2C2E3_check
  · exact qDT2C2E4_check
  · exact qDT2C2E5_check
  · exact qDT2C2E6_check
  · exact qDT2C2E7_check
  · exact qDT2C2E8_check
  · exact qDT2C2E9_check
  · exact qDT2C2E10_check
theorem qDT2C2_relation {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K):
    (∑ j:Fin 8,qDT2WVal x j*qDVVal x j 2)+
      (∑ i:Fin 10,qDT2B2Val x i*qDGVal x i)=1:=by
  have h:=outerProducts_value_zero hp 5 10 (qDirectInner x) (qDirectOuter x) qDT2Pairs2 10
    qDT2C2B qDT2C2K qDT2C2M qDT2C2_bound qDT2C2_checks
  simp only [qDT2Pairs2,outerProductsValue] at h
  rw [qDNeg_eval hp x,qDOne_eval x,neg_one_mul] at h
  norm_num [qDT2WVal,qDT2WData,qDVVal,qDVData,qDT2B2Val,qDT2B2Data,qDGVal,qDGData,Fin.sum_univ_succ]
  linear_combination h
#print axioms qDT2C2_relation
end
end MultiplicationBudget.BReflection.OcticRank
