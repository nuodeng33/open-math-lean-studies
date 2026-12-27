import BReflection.TenthGChart
import BReflection.NinthPackedChart
namespace MultiplicationBudget.BReflection.TenthG
noncomputable section
open MultiplicationBudget.BReflection.Ninth (Term termEval evalTerms termEval_explicit oddDegree termEval_map)
set_option maxHeartbeats 3000000
def axisDiv (j : Fin 9) : ℕ := rowWt j % 2
def axisWeight : Fin 10→ℕ := ![1,2,10,1,4,4,1,6,6,1]
def axisMin : Fin 9→ℕ := ![6,4,6,10,6,6,12,8,8]
def axisTerm (j : Fin 9) (t : Term) : Term := ⟨t.c,fun i=>if i=0 then oddDegree t.e-axisDiv j else if i=3 then 0 else t.e i⟩
def axisTerms (j : Fin 9) : List Term := (terms j).map (axisTerm j)
def axisVec {K : Type*} [CommRing K] (q : Fin 10→K) : Fin 10→K := ![q 0,q 1,q 2*q 0,1,q 4,q 5,q 6,q 7,q 8*q 0,q 9]
def axisEval {K : Type*} [CommRing K] (j : Fin 9) (q : Fin 10→K) : K := evalTerms (axisTerms j) q
def axisInit {K : Type*} [CommRing K] (j : Fin 9) (q : Fin 10→K) : K := evalTerms ((axisTerms j).filter (fun t=>weightedNatDegree axisWeight t.e=axisMin j)) q
theorem axisMin_valid (j : Fin 9) (t : Term) (ht : t∈axisTerms j) : axisMin j≤weightedNatDegree axisWeight t.e := by
  have h : (axisTerms j).all (fun t=>decide (axisMin j≤weightedNatDegree axisWeight t.e))=true := by fin_cases j <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h t ht)
theorem axis_term_factor {K : Type*} [CommRing K] (j : Fin 9) (q : Fin 10→K) (t : Term) (ht : t∈terms j) :
    termEval (axisVec q) t=q 0^(axisDiv j)*termEval q (axisTerm j t) := by
  have hp : axisDiv j≤oddDegree t.e := by unfold axisDiv; rw [←(terms_valid j t ht).2.1]; exact Nat.mod_le _ _
  have hh : q 0^(axisDiv j)*q 0^(oddDegree t.e-axisDiv j)=q 0^(oddDegree t.e) := by rw [←pow_add,Nat.add_sub_of_le hp]
  calc
    _=q 0^(oddDegree t.e)*((t.c:K)*q 1^(t.e 1)*q 2^(t.e 2)*q 4^(t.e 4)*q 5^(t.e 5)*q 6^(t.e 6)*q 7^(t.e 7)*q 8^(t.e 8)*q 9^(t.e 9)) := by
      rw [termEval_explicit]
      change (t.c:K)*q 0^(t.e 0)*q 1^(t.e 1)*(q 2*q 0)^(t.e 2)*1^(t.e 3)*q 4^(t.e 4)*q 5^(t.e 5)*q 6^(t.e 6)*q 7^(t.e 7)*(q 8*q 0)^(t.e 8)*q 9^(t.e 9)=_
      simp only [mul_pow,one_pow,oddDegree,pow_add]
      ring
    _=_ := by
      rw [←hh,termEval_explicit]
      simp [axisTerm]; ring
theorem axis_row_factor {K : Type*} [CommRing K] (j : Fin 9) (q : Fin 10→K) :
    evalTerms (terms j) (axisVec q)=q 0^(axisDiv j)*axisEval j q := by
  unfold axisEval axisTerms evalTerms
  rw [←List.sum_map_mul_left,List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  exact axis_term_factor j q t ht
theorem axis_all_zero {K : Type*} [Field K] (q : Fin 10→K) (ha : q 0≠0) (h : ∀ j,evalTerms (terms j) (axisVec q)=0) : ∀ j,axisEval j q=0 := by
  intro j; have he:=axis_row_factor j q; rw [h j] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ ha)
#print axioms axisMin_valid
#print axioms axis_row_factor
#print axioms axis_all_zero
end
end MultiplicationBudget.BReflection.TenthG
