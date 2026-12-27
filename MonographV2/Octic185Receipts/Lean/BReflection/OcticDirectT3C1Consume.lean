import BReflection.OcticDirectT3C1G0_1
import BReflection.OcticDirectT3C1G2_3
import BReflection.OcticDirectT3C1G4_5_6
import BReflection.OcticDirectT3C1G7_8_9_10
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT3C1B:Fin 11→ℕ:=![2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64]
def qDT3C1K:Fin 11→ℕ:=![16,16,16,16,16,16,16,15,15,14,10]
def qDT3C1M:Fin 11→ℕ:=![207118202,208976816,114009508,71540101,38237382,19942556,9822768,4353139,1701224,468800,65468]
theorem qDT3C1_checks:
    ∀ j:Fin 11,checkProductListModZero (qDT3C1B j) 10007 5 10
      (qDT3C1K j) (qDT3C1M j) (outerProductsAt j.val qDT3Pairs1)=true:=by
  intro j
  fin_cases j
  · exact qDT3C1E0_check
  · exact qDT3C1E1_check
  · exact qDT3C1E2_check
  · exact qDT3C1E3_check
  · exact qDT3C1E4_check
  · exact qDT3C1E5_check
  · exact qDT3C1E6_check
  · exact qDT3C1E7_check
  · exact qDT3C1E8_check
  · exact qDT3C1E9_check
  · exact qDT3C1E10_check
theorem qDT3C1_relation {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K):
    (∑ j:Fin 8,qDT3WVal x j*qDVVal x j 1)+
      (∑ i:Fin 10,qDT3B1Val x i*qDGVal x i)=0:=by
  have h:=outerProducts_value_zero hp 5 10 (qDirectInner x) (qDirectOuter x) qDT3Pairs1 10
    qDT3C1B qDT3C1K qDT3C1M qDT3C1_bound qDT3C1_checks
  simp only [qDT3Pairs1,outerProductsValue] at h
  norm_num [qDT3WVal,qDT3WData,qDVVal,qDVData,qDT3B1Val,qDT3B1Data,qDGVal,qDGData,Fin.sum_univ_succ]
  linear_combination h
#print axioms qDT3C1_relation
end
end MultiplicationBudget.BReflection.OcticRank
