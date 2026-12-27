import BReflection.OcticDirectT2C4G0_1
import BReflection.OcticDirectT2C4G2_3
import BReflection.OcticDirectT2C4G4_5_6
import BReflection.OcticDirectT2C4G7_8_9_10
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT2C4B:Fin 11→ℕ:=![2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64]
def qDT2C4K:Fin 11→ℕ:=![16,16,16,16,16,16,16,15,15,14,10]
def qDT2C4M:Fin 11→ℕ:=![175667311,185234398,106581597,66767088,35752560,18155666,8371561,3637692,1288843,339944,22198]
theorem qDT2C4_checks:
    ∀ j:Fin 11,checkProductListModZero (qDT2C4B j) 10007 5 10
      (qDT2C4K j) (qDT2C4M j) (outerProductsAt j.val qDT2Pairs4)=true:=by
  intro j
  fin_cases j
  · exact qDT2C4E0_check
  · exact qDT2C4E1_check
  · exact qDT2C4E2_check
  · exact qDT2C4E3_check
  · exact qDT2C4E4_check
  · exact qDT2C4E5_check
  · exact qDT2C4E6_check
  · exact qDT2C4E7_check
  · exact qDT2C4E8_check
  · exact qDT2C4E9_check
  · exact qDT2C4E10_check
theorem qDT2C4_relation {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K):
    (∑ j:Fin 8,qDT2WVal x j*qDVVal x j 4)+
      (∑ i:Fin 10,qDT2B4Val x i*qDGVal x i)=0:=by
  have h:=outerProducts_value_zero hp 5 10 (qDirectInner x) (qDirectOuter x) qDT2Pairs4 10
    qDT2C4B qDT2C4K qDT2C4M qDT2C4_bound qDT2C4_checks
  simp only [qDT2Pairs4,outerProductsValue] at h
  norm_num [qDT2WVal,qDT2WData,qDVVal,qDVData,qDT2B4Val,qDT2B4Data,qDGVal,qDGData,Fin.sum_univ_succ]
  linear_combination h
#print axioms qDT2C4_relation
end
end MultiplicationBudget.BReflection.OcticRank
