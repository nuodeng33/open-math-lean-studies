import BReflection.OcticDirectT1C3G0_1
import BReflection.OcticDirectT1C3G2_3
import BReflection.OcticDirectT1C3G4_5_6
import BReflection.OcticDirectT1C3G7_8_9_10_11
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT1C3B:Fin 12→ℕ:=![2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64]
def qDT1C3K:Fin 12→ℕ:=![17,16,16,16,16,16,16,16,15,15,14,10]
def qDT1C3M:Fin 12→ℕ:=![197576118,255439542,172252456,113553413,66810941,35750488,18014122,8120822,3282538,981564,221142,14219]
theorem qDT1C3_checks:
    ∀ j:Fin 12,checkProductListModZero (qDT1C3B j) 10007 5 10
      (qDT1C3K j) (qDT1C3M j) (outerProductsAt j.val qDT1Pairs3)=true:=by
  intro j
  fin_cases j
  · exact qDT1C3E0_check
  · exact qDT1C3E1_check
  · exact qDT1C3E2_check
  · exact qDT1C3E3_check
  · exact qDT1C3E4_check
  · exact qDT1C3E5_check
  · exact qDT1C3E6_check
  · exact qDT1C3E7_check
  · exact qDT1C3E8_check
  · exact qDT1C3E9_check
  · exact qDT1C3E10_check
  · exact qDT1C3E11_check
theorem qDT1C3_relation {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K):
    (∑ j:Fin 8,qDT1WVal x j*qDVVal x j 3)+
      (∑ i:Fin 10,qDT1B3Val x i*qDGVal x i)=0:=by
  have h:=outerProducts_value_zero hp 5 10 (qDirectInner x) (qDirectOuter x) qDT1Pairs3 11
    qDT1C3B qDT1C3K qDT1C3M qDT1C3_bound qDT1C3_checks
  simp only [qDT1Pairs3,outerProductsValue] at h
  norm_num [qDT1WVal,qDT1WData,qDVVal,qDVData,qDT1B3Val,qDT1B3Data,qDGVal,qDGData,Fin.sum_univ_succ]
  linear_combination h
#print axioms qDT1C3_relation
end
end MultiplicationBudget.BReflection.OcticRank
