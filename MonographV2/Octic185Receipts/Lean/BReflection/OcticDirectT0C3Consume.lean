import BReflection.OcticDirectT0C3G0_1
import BReflection.OcticDirectT0C3G2_3
import BReflection.OcticDirectT0C3G4_5_6
import BReflection.OcticDirectT0C3G7_8_9_10_11
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT0C3B:Fin 12→ℕ:=![2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64]
def qDT0C3K:Fin 12→ℕ:=![17,16,16,16,16,16,16,16,15,15,14,10]
def qDT0C3M:Fin 12→ℕ:=![197782594,255079670,172802055,113958770,67332447,35714380,17633838,7979597,3217140,1013604,256742,20345]
theorem qDT0C3_checks:
    ∀ j:Fin 12,checkProductListModZero (qDT0C3B j) 10007 5 10
      (qDT0C3K j) (qDT0C3M j) (outerProductsAt j.val qDT0Pairs3)=true:=by
  intro j
  fin_cases j
  · exact qDT0C3E0_check
  · exact qDT0C3E1_check
  · exact qDT0C3E2_check
  · exact qDT0C3E3_check
  · exact qDT0C3E4_check
  · exact qDT0C3E5_check
  · exact qDT0C3E6_check
  · exact qDT0C3E7_check
  · exact qDT0C3E8_check
  · exact qDT0C3E9_check
  · exact qDT0C3E10_check
  · exact qDT0C3E11_check
theorem qDT0C3_relation {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K):
    (∑ j:Fin 8,qDT0WVal x j*qDVVal x j 3)+
      (∑ i:Fin 10,qDT0B3Val x i*qDGVal x i)=0:=by
  have h:=outerProducts_value_zero hp 5 10 (qDirectInner x) (qDirectOuter x) qDT0Pairs3 11
    qDT0C3B qDT0C3K qDT0C3M qDT0C3_bound qDT0C3_checks
  simp only [qDT0Pairs3,outerProductsValue] at h
  norm_num [qDT0WVal,qDT0WData,qDVVal,qDVData,qDT0B3Val,qDT0B3Data,qDGVal,qDGData,Fin.sum_univ_succ]
  linear_combination h
#print axioms qDT0C3_relation
end
end MultiplicationBudget.BReflection.OcticRank
