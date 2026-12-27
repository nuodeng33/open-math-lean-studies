import BReflection.OcticDirectT1C4G0_1
import BReflection.OcticDirectT1C4G2_3
import BReflection.OcticDirectT1C4G4_5_6
import BReflection.OcticDirectT1C4G7_8_9_10
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT1C4B:Fin 11→ℕ:=![2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64]
def qDT1C4K:Fin 11→ℕ:=![16,16,16,16,16,16,16,15,15,14,10]
def qDT1C4M:Fin 11→ℕ:=![173521282,185397922,105524449,66710781,36111511,18345752,8565692,3737926,1250670,269267,29693]
theorem qDT1C4_checks:
    ∀ j:Fin 11,checkProductListModZero (qDT1C4B j) 10007 5 10
      (qDT1C4K j) (qDT1C4M j) (outerProductsAt j.val qDT1Pairs4)=true:=by
  intro j
  fin_cases j
  · exact qDT1C4E0_check
  · exact qDT1C4E1_check
  · exact qDT1C4E2_check
  · exact qDT1C4E3_check
  · exact qDT1C4E4_check
  · exact qDT1C4E5_check
  · exact qDT1C4E6_check
  · exact qDT1C4E7_check
  · exact qDT1C4E8_check
  · exact qDT1C4E9_check
  · exact qDT1C4E10_check
theorem qDT1C4_relation {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K):
    (∑ j:Fin 8,qDT1WVal x j*qDVVal x j 4)+
      (∑ i:Fin 10,qDT1B4Val x i*qDGVal x i)=0:=by
  have h:=outerProducts_value_zero hp 5 10 (qDirectInner x) (qDirectOuter x) qDT1Pairs4 10
    qDT1C4B qDT1C4K qDT1C4M qDT1C4_bound qDT1C4_checks
  simp only [qDT1Pairs4,outerProductsValue] at h
  norm_num [qDT1WVal,qDT1WData,qDVVal,qDVData,qDT1B4Val,qDT1B4Data,qDGVal,qDGData,Fin.sum_univ_succ]
  linear_combination h
#print axioms qDT1C4_relation
end
end MultiplicationBudget.BReflection.OcticRank
