import BReflection.OcticDirectT1C0G0_1
import BReflection.OcticDirectT1C0G2_3
import BReflection.OcticDirectT1C0G4_5_6
import BReflection.OcticDirectT1C0G7_8_9_10_11
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def qDT1C0B:Fin 12→ℕ:=![2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64,2^64]
def qDT1C0K:Fin 12→ℕ:=![17,16,16,16,16,16,16,16,15,15,14,10]
def qDT1C0M:Fin 12→ℕ:=![276074427,321255300,200736042,132777946,78119576,41759532,21139910,10058281,4084596,1239365,217725,10376]
theorem qDT1C0_checks:
    ∀ j:Fin 12,checkProductListModZero (qDT1C0B j) 10007 5 10
      (qDT1C0K j) (qDT1C0M j) (outerProductsAt j.val qDT1Pairs0)=true:=by
  intro j
  fin_cases j
  · exact qDT1C0E0_check
  · exact qDT1C0E1_check
  · exact qDT1C0E2_check
  · exact qDT1C0E3_check
  · exact qDT1C0E4_check
  · exact qDT1C0E5_check
  · exact qDT1C0E6_check
  · exact qDT1C0E7_check
  · exact qDT1C0E8_check
  · exact qDT1C0E9_check
  · exact qDT1C0E10_check
  · exact qDT1C0E11_check
theorem qDT1C0_relation {K:Type*} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K):
    (∑ j:Fin 8,qDT1WVal x j*qDVVal x j 0)+
      (∑ i:Fin 10,qDT1B0Val x i*qDGVal x i)=0:=by
  have h:=outerProducts_value_zero hp 5 10 (qDirectInner x) (qDirectOuter x) qDT1Pairs0 11
    qDT1C0B qDT1C0K qDT1C0M qDT1C0_bound qDT1C0_checks
  simp only [qDT1Pairs0,outerProductsValue] at h
  norm_num [qDT1WVal,qDT1WData,qDVVal,qDVData,qDT1B0Val,qDT1B0Data,qDGVal,qDGData,Fin.sum_univ_succ]
  linear_combination h
#print axioms qDT1C0_relation
end
end MultiplicationBudget.BReflection.OcticRank
