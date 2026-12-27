import BReflection.OcticDirectT3C4G0_1
import BReflection.OcticDirectT3C4G2_3
import BReflection.OcticDirectT3C4G4_5_6
import BReflection.OcticDirectT3C4G7_8_9_10
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT3C4B:Fin 11→ℕ:=![2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64]
def qDT3C4K:Fin 11→ℕ:=![16,16,16,16,16,16,16,15,15,14,10]
def qDT3C4M:Fin 11→ℕ:=![176283510,186628434,107513737,68659179,37428309,18932484,9033389,3738726,1325400,305892,27759]
theorem qDT3C4_checks:
    ∀ j:Fin 11,checkProductListModZero (qDT3C4B j) 10007 5 10
      (qDT3C4K j) (qDT3C4M j) (outerProductsAt j.val qDT3Pairs4)=true:=by
  intro j
  fin_cases j
  · exact qDT3C4E0_check
  · exact qDT3C4E1_check
  · exact qDT3C4E2_check
  · exact qDT3C4E3_check
  · exact qDT3C4E4_check
  · exact qDT3C4E5_check
  · exact qDT3C4E6_check
  · exact qDT3C4E7_check
  · exact qDT3C4E8_check
  · exact qDT3C4E9_check
  · exact qDT3C4E10_check
theorem qDT3C4_relation {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K):
    (∑ j:Fin 8,qDT3WVal x j*qDVVal x j 4)+
      (∑ i:Fin 10,qDT3B4Val x i*qDGVal x i)=0:=by
  have h:=outerProducts_value_zero hp 5 10 (qDirectInner x) (qDirectOuter x) qDT3Pairs4 10
    qDT3C4B qDT3C4K qDT3C4M qDT3C4_bound qDT3C4_checks
  simp only [qDT3Pairs4,outerProductsValue] at h
  norm_num [qDT3WVal,qDT3WData,qDVVal,qDVData,qDT3B4Val,qDT3B4Data,qDGVal,qDGData,Fin.sum_univ_succ]
  linear_combination h
#print axioms qDT3C4_relation
end
end MultiplicationBudget.BReflection.OcticRank
