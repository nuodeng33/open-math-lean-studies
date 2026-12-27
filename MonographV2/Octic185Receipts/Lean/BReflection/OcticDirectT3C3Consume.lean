import BReflection.OcticDirectT3C3G0_1
import BReflection.OcticDirectT3C3G2_3
import BReflection.OcticDirectT3C3G4_5_6
import BReflection.OcticDirectT3C3G7_8_9_10_11
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT3C3B:Fin 12→ℕ:=![2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64]
def qDT3C3K:Fin 12→ℕ:=![17,16,16,16,16,16,16,16,15,15,14,10]
def qDT3C3M:Fin 12→ℕ:=![203240880,257535054,174767904,115488754,67857901,35312884,17314785,7979252,3109572,1024242,227202,20175]
theorem qDT3C3_checks:
    ∀ j:Fin 12,checkProductListModZero (qDT3C3B j) 10007 5 10
      (qDT3C3K j) (qDT3C3M j) (outerProductsAt j.val qDT3Pairs3)=true:=by
  intro j
  fin_cases j
  · exact qDT3C3E0_check
  · exact qDT3C3E1_check
  · exact qDT3C3E2_check
  · exact qDT3C3E3_check
  · exact qDT3C3E4_check
  · exact qDT3C3E5_check
  · exact qDT3C3E6_check
  · exact qDT3C3E7_check
  · exact qDT3C3E8_check
  · exact qDT3C3E9_check
  · exact qDT3C3E10_check
  · exact qDT3C3E11_check
theorem qDT3C3_relation {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K):
    (∑ j:Fin 8,qDT3WVal x j*qDVVal x j 3)+
      (∑ i:Fin 10,qDT3B3Val x i*qDGVal x i)=1:=by
  have h:=outerProducts_value_zero hp 5 10 (qDirectInner x) (qDirectOuter x) qDT3Pairs3 11
    qDT3C3B qDT3C3K qDT3C3M qDT3C3_bound qDT3C3_checks
  simp only [qDT3Pairs3,outerProductsValue] at h
  rw [qDNeg_eval hp x,qDOne_eval x,neg_one_mul] at h
  norm_num [qDT3WVal,qDT3WData,qDVVal,qDVData,qDT3B3Val,qDT3B3Data,qDGVal,qDGData,Fin.sum_univ_succ]
  linear_combination h
#print axioms qDT3C3_relation
end
end MultiplicationBudget.BReflection.OcticRank
