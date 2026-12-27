import BReflection.OcticDirectT2C0G0_1
import BReflection.OcticDirectT2C0G2_3
import BReflection.OcticDirectT2C0G4_5_6
import BReflection.OcticDirectT2C0G7_8_9_10_11
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT2C0B:Fin 12→ℕ:=![2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64]
def qDT2C0K:Fin 12→ℕ:=![17,16,16,16,16,16,16,16,15,15,14,10]
def qDT2C0M:Fin 12→ℕ:=![279340404,316403492,197859449,131812648,77353022,42257531,21212074,10047794,4187065,1434002,344952,23477]
theorem qDT2C0_checks:
    ∀ j:Fin 12,checkProductListModZero (qDT2C0B j) 10007 5 10
      (qDT2C0K j) (qDT2C0M j) (outerProductsAt j.val qDT2Pairs0)=true:=by
  intro j
  fin_cases j
  · exact qDT2C0E0_check
  · exact qDT2C0E1_check
  · exact qDT2C0E2_check
  · exact qDT2C0E3_check
  · exact qDT2C0E4_check
  · exact qDT2C0E5_check
  · exact qDT2C0E6_check
  · exact qDT2C0E7_check
  · exact qDT2C0E8_check
  · exact qDT2C0E9_check
  · exact qDT2C0E10_check
  · exact qDT2C0E11_check
theorem qDT2C0_relation {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K):
    (∑ j:Fin 8,qDT2WVal x j*qDVVal x j 0)+
      (∑ i:Fin 10,qDT2B0Val x i*qDGVal x i)=0:=by
  have h:=outerProducts_value_zero hp 5 10 (qDirectInner x) (qDirectOuter x) qDT2Pairs0 11
    qDT2C0B qDT2C0K qDT2C0M qDT2C0_bound qDT2C0_checks
  simp only [qDT2Pairs0,outerProductsValue] at h
  norm_num [qDT2WVal,qDT2WData,qDVVal,qDVData,qDT2B0Val,qDT2B0Data,qDGVal,qDGData,Fin.sum_univ_succ]
  linear_combination h
#print axioms qDT2C0_relation
end
end MultiplicationBudget.BReflection.OcticRank
