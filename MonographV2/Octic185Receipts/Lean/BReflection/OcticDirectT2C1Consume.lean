import BReflection.OcticDirectT2C1G0_1
import BReflection.OcticDirectT2C1G2_3
import BReflection.OcticDirectT2C1G4_5_6
import BReflection.OcticDirectT2C1G7_8_9_10
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT2C1B:Fin 11→ℕ:=![2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64]
def qDT2C1K:Fin 11→ℕ:=![16,16,16,16,16,16,16,15,15,14,10]
def qDT2C1M:Fin 11→ℕ:=![203162405,207628602,115337195,73477447,39775543,20818951,10104359,4591261,1736376,509136,58601]
theorem qDT2C1_checks:
    ∀ j:Fin 11,checkProductListModZero (qDT2C1B j) 10007 5 10
      (qDT2C1K j) (qDT2C1M j) (outerProductsAt j.val qDT2Pairs1)=true:=by
  intro j
  fin_cases j
  · exact qDT2C1E0_check
  · exact qDT2C1E1_check
  · exact qDT2C1E2_check
  · exact qDT2C1E3_check
  · exact qDT2C1E4_check
  · exact qDT2C1E5_check
  · exact qDT2C1E6_check
  · exact qDT2C1E7_check
  · exact qDT2C1E8_check
  · exact qDT2C1E9_check
  · exact qDT2C1E10_check
theorem qDT2C1_relation {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K):
    (∑ j:Fin 8,qDT2WVal x j*qDVVal x j 1)+
      (∑ i:Fin 10,qDT2B1Val x i*qDGVal x i)=0:=by
  have h:=outerProducts_value_zero hp 5 10 (qDirectInner x) (qDirectOuter x) qDT2Pairs1 10
    qDT2C1B qDT2C1K qDT2C1M qDT2C1_bound qDT2C1_checks
  simp only [qDT2Pairs1,outerProductsValue] at h
  norm_num [qDT2WVal,qDT2WData,qDVVal,qDVData,qDT2B1Val,qDT2B1Data,qDGVal,qDGData,Fin.sum_univ_succ]
  linear_combination h
#print axioms qDT2C1_relation
end
end MultiplicationBudget.BReflection.OcticRank
