import BReflection.OcticDirectT0C0G0_1
import BReflection.OcticDirectT0C0G2_3
import BReflection.OcticDirectT0C0G4_5_6
import BReflection.OcticDirectT0C0G7_8_9_10_11
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT0C0B:Fin 12→ℕ:=![2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64]
def qDT0C0K:Fin 12→ℕ:=![17,16,16,16,16,16,16,16,15,15,14,10]
def qDT0C0M:Fin 12→ℕ:=![276540952,320687945,198538228,132873853,77135849,41906700,21378605,10102202,3968109,1326702,253478,13541]
theorem qDT0C0_checks:
    ∀ j:Fin 12,checkProductListModZero (qDT0C0B j) 10007 5 10
      (qDT0C0K j) (qDT0C0M j) (outerProductsAt j.val qDT0Pairs0)=true:=by
  intro j
  fin_cases j
  · exact qDT0C0E0_check
  · exact qDT0C0E1_check
  · exact qDT0C0E2_check
  · exact qDT0C0E3_check
  · exact qDT0C0E4_check
  · exact qDT0C0E5_check
  · exact qDT0C0E6_check
  · exact qDT0C0E7_check
  · exact qDT0C0E8_check
  · exact qDT0C0E9_check
  · exact qDT0C0E10_check
  · exact qDT0C0E11_check
theorem qDT0C0_relation {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K):
    (∑ j:Fin 8,qDT0WVal x j*qDVVal x j 0)+
      (∑ i:Fin 10,qDT0B0Val x i*qDGVal x i)=1:=by
  have h:=outerProducts_value_zero hp 5 10 (qDirectInner x) (qDirectOuter x) qDT0Pairs0 11
    qDT0C0B qDT0C0K qDT0C0M qDT0C0_bound qDT0C0_checks
  simp only [qDT0Pairs0,outerProductsValue] at h
  rw [qDNeg_eval hp x,qDOne_eval x,neg_one_mul] at h
  norm_num [qDT0WVal,qDT0WData,qDVVal,qDVData,qDT0B0Val,qDT0B0Data,qDGVal,qDGData,Fin.sum_univ_succ]
  linear_combination h
#print axioms qDT0C0_relation
end
end MultiplicationBudget.BReflection.OcticRank
