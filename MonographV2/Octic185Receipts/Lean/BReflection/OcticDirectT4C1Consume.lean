import BReflection.OcticDirectT4C1G0_1
import BReflection.OcticDirectT4C1G2_3
import BReflection.OcticDirectT4C1G4_5_6
import BReflection.OcticDirectT4C1G7_8_9_10
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT4C1B:Fin 11→ℕ:=![2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64]
def qDT4C1K:Fin 11→ℕ:=![16,16,16,16,16,16,16,15,15,14,10]
def qDT4C1M:Fin 11→ℕ:=![203902533,205416701,112698075,71048317,38028848,20751800,10280273,4769774,1789446,511184,63106]
theorem qDT4C1_checks:
    ∀ j:Fin 11,checkProductListModZero (qDT4C1B j) 10007 5 10
      (qDT4C1K j) (qDT4C1M j) (outerProductsAt j.val qDT4Pairs1)=true:=by
  intro j
  fin_cases j
  · exact qDT4C1E0_check
  · exact qDT4C1E1_check
  · exact qDT4C1E2_check
  · exact qDT4C1E3_check
  · exact qDT4C1E4_check
  · exact qDT4C1E5_check
  · exact qDT4C1E6_check
  · exact qDT4C1E7_check
  · exact qDT4C1E8_check
  · exact qDT4C1E9_check
  · exact qDT4C1E10_check
theorem qDT4C1_relation {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K):
    (∑ j:Fin 8,qDT4WVal x j*qDVVal x j 1)+
      (∑ i:Fin 10,qDT4B1Val x i*qDGVal x i)=0:=by
  have h:=outerProducts_value_zero hp 5 10 (qDirectInner x) (qDirectOuter x) qDT4Pairs1 10
    qDT4C1B qDT4C1K qDT4C1M qDT4C1_bound qDT4C1_checks
  simp only [qDT4Pairs1,outerProductsValue] at h
  norm_num [qDT4WVal,qDT4WData,qDVVal,qDVData,qDT4B1Val,qDT4B1Data,qDGVal,qDGData,Fin.sum_univ_succ]
  linear_combination h
#print axioms qDT4C1_relation
end
end MultiplicationBudget.BReflection.OcticRank
