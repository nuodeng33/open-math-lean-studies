import BReflection.OcticDirectT0C4G0_1
import BReflection.OcticDirectT0C4G2_3
import BReflection.OcticDirectT0C4G4_5_6
import BReflection.OcticDirectT0C4G7_8_9_10
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT0C4B:Fin 11→ℕ:=![2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64]
def qDT0C4K:Fin 11→ℕ:=![16,16,16,16,16,16,16,15,15,14,10]
def qDT0C4M:Fin 11→ℕ:=![177071472,185019436,106416942,66489380,35877487,18431582,8392245,3488917,1150870,298737,21839]
theorem qDT0C4_checks:
    ∀ j:Fin 11,checkProductListModZero (qDT0C4B j) 10007 5 10
      (qDT0C4K j) (qDT0C4M j) (outerProductsAt j.val qDT0Pairs4)=true:=by
  intro j
  fin_cases j
  · exact qDT0C4E0_check
  · exact qDT0C4E1_check
  · exact qDT0C4E2_check
  · exact qDT0C4E3_check
  · exact qDT0C4E4_check
  · exact qDT0C4E5_check
  · exact qDT0C4E6_check
  · exact qDT0C4E7_check
  · exact qDT0C4E8_check
  · exact qDT0C4E9_check
  · exact qDT0C4E10_check
theorem qDT0C4_relation {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K):
    (∑ j:Fin 8,qDT0WVal x j*qDVVal x j 4)+
      (∑ i:Fin 10,qDT0B4Val x i*qDGVal x i)=0:=by
  have h:=outerProducts_value_zero hp 5 10 (qDirectInner x) (qDirectOuter x) qDT0Pairs4 10
    qDT0C4B qDT0C4K qDT0C4M qDT0C4_bound qDT0C4_checks
  simp only [qDT0Pairs4,outerProductsValue] at h
  norm_num [qDT0WVal,qDT0WData,qDVVal,qDVData,qDT0B4Val,qDT0B4Data,qDGVal,qDGData,Fin.sum_univ_succ]
  linear_combination h
#print axioms qDT0C4_relation
end
end MultiplicationBudget.BReflection.OcticRank
