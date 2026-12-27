import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import BReflection.OcticOuterSlices
import BReflection.OcticRankCommonBase
import Mathlib.Tactic.NormNum.Prime
namespace MultiplicationBudget.BReflection.OcticRank
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000
noncomputable section

/-- The exact five coefficient identities of a compact cofactor vector
give one actual directional variable zero on the original eight row
equations and ten already-certified base generators. -/
theorem direction_zero_of_columns {K:Type*} [CommRing K]
    (V:Fin 8→Fin 5→K) (b:Fin 10→K) (d:Fin 5→K)
    (w:Fin 8→K) (C:Fin 5→Fin 10→K) (t:Fin 5)
    (hV:∀ j,∑ k:Fin 5,V j k*d k=0)
    (hb:∀ i,b i=0)
    (hcol:∀ k,
      (∑ j:Fin 8,w j*V j k)+(∑ i:Fin 10,C k i*b i)=if k=t then 1 else 0):
    d t=0:=by
  have hc:∀ k:Fin 5,(∑ j:Fin 8,w j*V j k)=if k=t then 1 else 0 := by
    intro k
    simpa [hb] using hcol k
  calc
    d t = ∑ k:Fin 5,(if k=t then 1 else 0)*d k := by
      symm
      rw [Finset.sum_eq_single t]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
    _ = ∑ k:Fin 5,(∑ j:Fin 8,w j*V j k)*d k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hc k]
    _ = ∑ j:Fin 8,w j*(∑ k:Fin 5,V j k*d k) := by
      simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]
    _ = 0 := by simp [hV]

/-- The actual certified base identities can be reused in a cast-zero
ring, including the zero quotient, without prematurely assuming CharP. -/
theorem octic_common_base_all_zero {K:Type*} [CommRing K] (hp:(10007:K)=0)
    (g x t u c r:K)
    (h1:baseRow1 g x t u c r=0) (h2:baseRow2 g x t u c r=0) (h3:baseRow3 g x t u c r=0):
    ∀ i:Fin 10,(![baseGB1 g x t u c r,baseGB2 g x t u c r,baseGB3 g x t u c r,
      baseGB4 g x t u c r,baseGB5 g x t u c r,baseGB6 g x t u c r,
      baseGB7 g x t u c r,baseGB8 g x t u c r,baseGB9 g x t u c r,baseGB10 g x t u c r]:Fin 10→K) i=0:=by
  by_cases hK:Nontrivial K
  · let _ : Nontrivial K := hK
    have hprime : Nat.Prime 10007 := by norm_num
    let _ : CharP K 10007 := (CharP.charP_iff_prime_eq_zero hprime).2 hp
    intro i
    fin_cases i
    · exact baseGB1_zero g x t u c r h2 h3
    · exact baseGB2_zero g x t u c r h2
    · exact baseGB3_zero g x t u c r h1
    · exact baseGB4_zero g x t u c r h2 h3
    · exact baseGB5_zero g x t u c r h2 h3
    · exact baseGB6_zero g x t u c r h2 h3
    · exact baseGB7_zero g x t u c r h1 h2
    · exact baseGB8_zero g x t u c r h1 h2 h3
    · exact baseGB9_zero g x t u c r h1 h2 h3
    · exact baseGB10_zero g x t u c r h1 h2 h3
  · let _ : Subsingleton K :=not_nontrivial_iff_subsingleton.mp hK
    intro i
    exact Subsingleton.elim _ _

#print axioms direction_zero_of_columns
#print axioms octic_common_base_all_zero
end
end MultiplicationBudget.BReflection.OcticRank
