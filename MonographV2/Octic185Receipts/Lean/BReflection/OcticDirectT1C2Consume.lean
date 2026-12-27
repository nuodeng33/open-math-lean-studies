import BReflection.OcticDirectT1C2G0_1
import BReflection.OcticDirectT1C2G2_3
import BReflection.OcticDirectT1C2G4_5_6
import BReflection.OcticDirectT1C2G7_8_9_10
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT1C2B:Fin 11→ℕ:=![2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64]
def qDT1C2K:Fin 11→ℕ:=![16,16,16,16,16,16,16,15,15,14,10]
def qDT1C2M:Fin 11→ℕ:=![177238804,182532610,100463123,63264471,34759026,17954584,8767656,3752178,1367223,307922,37472]
theorem qDT1C2_checks:
    ∀ j:Fin 11,checkProductListModZero (qDT1C2B j) 10007 5 10
      (qDT1C2K j) (qDT1C2M j) (outerProductsAt j.val qDT1Pairs2)=true:=by
  intro j
  fin_cases j
  · exact qDT1C2E0_check
  · exact qDT1C2E1_check
  · exact qDT1C2E2_check
  · exact qDT1C2E3_check
  · exact qDT1C2E4_check
  · exact qDT1C2E5_check
  · exact qDT1C2E6_check
  · exact qDT1C2E7_check
  · exact qDT1C2E8_check
  · exact qDT1C2E9_check
  · exact qDT1C2E10_check
theorem qDT1C2_relation {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K):
    (∑ j:Fin 8,qDT1WVal x j*qDVVal x j 2)+
      (∑ i:Fin 10,qDT1B2Val x i*qDGVal x i)=0:=by
  have h:=outerProducts_value_zero hp 5 10 (qDirectInner x) (qDirectOuter x) qDT1Pairs2 10
    qDT1C2B qDT1C2K qDT1C2M qDT1C2_bound qDT1C2_checks
  simp only [qDT1Pairs2,outerProductsValue] at h
  norm_num [qDT1WVal,qDT1WData,qDVVal,qDVData,qDT1B2Val,qDT1B2Data,qDGVal,qDGData,Fin.sum_univ_succ]
  linear_combination h
#print axioms qDT1C2_relation
end
end MultiplicationBudget.BReflection.OcticRank
