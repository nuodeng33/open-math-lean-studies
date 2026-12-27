import BReflection.OcticDirectT4C2G0_1
import BReflection.OcticDirectT4C2G2_3
import BReflection.OcticDirectT4C2G4_5_6
import BReflection.OcticDirectT4C2G7_8_9_10
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT4C2B:Fin 11→ℕ:=![2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64]
def qDT4C2K:Fin 11→ℕ:=![16,16,16,16,16,16,16,15,15,14,10]
def qDT4C2M:Fin 11→ℕ:=![175606407,180318695,95747982,60289264,33790431,18214237,8512006,3825793,1343913,363524,47978]
theorem qDT4C2_checks:
    ∀ j:Fin 11,checkProductListModZero (qDT4C2B j) 10007 5 10
      (qDT4C2K j) (qDT4C2M j) (outerProductsAt j.val qDT4Pairs2)=true:=by
  intro j
  fin_cases j
  · exact qDT4C2E0_check
  · exact qDT4C2E1_check
  · exact qDT4C2E2_check
  · exact qDT4C2E3_check
  · exact qDT4C2E4_check
  · exact qDT4C2E5_check
  · exact qDT4C2E6_check
  · exact qDT4C2E7_check
  · exact qDT4C2E8_check
  · exact qDT4C2E9_check
  · exact qDT4C2E10_check
theorem qDT4C2_relation {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K):
    (∑ j:Fin 8,qDT4WVal x j*qDVVal x j 2)+
      (∑ i:Fin 10,qDT4B2Val x i*qDGVal x i)=0:=by
  have h:=outerProducts_value_zero hp 5 10 (qDirectInner x) (qDirectOuter x) qDT4Pairs2 10
    qDT4C2B qDT4C2K qDT4C2M qDT4C2_bound qDT4C2_checks
  simp only [qDT4Pairs2,outerProductsValue] at h
  norm_num [qDT4WVal,qDT4WData,qDVVal,qDVData,qDT4B2Val,qDT4B2Data,qDGVal,qDGData,Fin.sum_univ_succ]
  linear_combination h
#print axioms qDT4C2_relation
end
end MultiplicationBudget.BReflection.OcticRank
