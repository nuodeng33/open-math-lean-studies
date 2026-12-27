import BReflection.OcticDirectT0C1G0_1
import BReflection.OcticDirectT0C1G2_3
import BReflection.OcticDirectT0C1G4_5_6
import BReflection.OcticDirectT0C1G7_8_9_10
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT0C1B:Fin 11→ℕ:=![2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64]
def qDT0C1K:Fin 11→ℕ:=![16,16,16,16,16,16,16,15,15,14,10]
def qDT0C1M:Fin 11→ℕ:=![202769642,205089763,114188545,73522913,40058411,20988321,10115409,4622132,1571054,457324,53578]
theorem qDT0C1_checks:
    ∀ j:Fin 11,checkProductListModZero (qDT0C1B j) 10007 5 10
      (qDT0C1K j) (qDT0C1M j) (outerProductsAt j.val qDT0Pairs1)=true:=by
  intro j
  fin_cases j
  · exact qDT0C1E0_check
  · exact qDT0C1E1_check
  · exact qDT0C1E2_check
  · exact qDT0C1E3_check
  · exact qDT0C1E4_check
  · exact qDT0C1E5_check
  · exact qDT0C1E6_check
  · exact qDT0C1E7_check
  · exact qDT0C1E8_check
  · exact qDT0C1E9_check
  · exact qDT0C1E10_check
theorem qDT0C1_relation {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K):
    (∑ j:Fin 8,qDT0WVal x j*qDVVal x j 1)+
      (∑ i:Fin 10,qDT0B1Val x i*qDGVal x i)=0:=by
  have h:=outerProducts_value_zero hp 5 10 (qDirectInner x) (qDirectOuter x) qDT0Pairs1 10
    qDT0C1B qDT0C1K qDT0C1M qDT0C1_bound qDT0C1_checks
  simp only [qDT0Pairs1,outerProductsValue] at h
  norm_num [qDT0WVal,qDT0WData,qDVVal,qDVData,qDT0B1Val,qDT0B1Data,qDGVal,qDGData,Fin.sum_univ_succ]
  linear_combination h
#print axioms qDT0C1_relation
end
end MultiplicationBudget.BReflection.OcticRank
