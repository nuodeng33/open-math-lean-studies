import BReflection.OcticDirectT1C1G0_1
import BReflection.OcticDirectT1C1G2_3
import BReflection.OcticDirectT1C1G4_5_6
import BReflection.OcticDirectT1C1G7_8_9_10
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT1C1B:Fin 11→ℕ:=![2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64]
def qDT1C1K:Fin 11→ℕ:=![16,16,16,16,16,16,16,15,15,14,10]
def qDT1C1M:Fin 11→ℕ:=![199623593,205115468,112413126,71276443,39205792,20845619,10314862,4654316,1786611,413548,44097]
theorem qDT1C1_checks:
    ∀ j:Fin 11,checkProductListModZero (qDT1C1B j) 10007 5 10
      (qDT1C1K j) (qDT1C1M j) (outerProductsAt j.val qDT1Pairs1)=true:=by
  intro j
  fin_cases j
  · exact qDT1C1E0_check
  · exact qDT1C1E1_check
  · exact qDT1C1E2_check
  · exact qDT1C1E3_check
  · exact qDT1C1E4_check
  · exact qDT1C1E5_check
  · exact qDT1C1E6_check
  · exact qDT1C1E7_check
  · exact qDT1C1E8_check
  · exact qDT1C1E9_check
  · exact qDT1C1E10_check
theorem qDT1C1_relation {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K):
    (∑ j:Fin 8,qDT1WVal x j*qDVVal x j 1)+
      (∑ i:Fin 10,qDT1B1Val x i*qDGVal x i)=1:=by
  have h:=outerProducts_value_zero hp 5 10 (qDirectInner x) (qDirectOuter x) qDT1Pairs1 10
    qDT1C1B qDT1C1K qDT1C1M qDT1C1_bound qDT1C1_checks
  simp only [qDT1Pairs1,outerProductsValue] at h
  rw [qDNeg_eval hp x,qDOne_eval x,neg_one_mul] at h
  norm_num [qDT1WVal,qDT1WData,qDVVal,qDVData,qDT1B1Val,qDT1B1Data,qDGVal,qDGData,Fin.sum_univ_succ]
  linear_combination h
#print axioms qDT1C1_relation
end
end MultiplicationBudget.BReflection.OcticRank
