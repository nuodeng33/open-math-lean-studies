import FirstPoleTiedScaling

/-! The integral row operations used before archiving the main and boundary equations. -/
namespace MultiplicationBudget.BReflection.Balanced.Central
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 6800000

def multiple (a : ℤ) (ts : List Term) : List Term :=
  ts.map fun t => ⟨a*t.c,t.e⟩

def variableTimes (i : Fin 11) (ts : List Term) : List Term :=
  ts.map fun t => ⟨t.c,fun j => (if i=j then 1 else 0)+t.e j⟩

variable {K : Type} [CommRing K]

theorem joined (w : Fin 11 → K) (l r : List Term) :
    evalTerms (l++r) w=evalTerms l w+evalTerms r w := by
  rw [evalTerms,List.map_append,List.sum_append]
  rfl

theorem multiplied (w : Fin 11 → K) (a : ℤ) (l : List Term) :
    evalTerms (multiple a l) w=(a:K)*evalTerms l w := by
  unfold evalTerms multiple
  rw [List.map_map,←List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply,termEval,Int.cast_mul,mul_assoc]

theorem raised (w : Fin 11 → K) (i : Fin 11) (l : List Term) :
    evalTerms (variableTimes i l) w=w i*evalTerms l w := by
  unfold evalTerms variableTimes
  rw [List.map_map,←List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  have h : (∏ j : Fin 11,w j^(if i=j then 1 else 0 : ℕ))=w i := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      rw [ite_eq_right (Ne.symm hj),pow_zero]
    · simp
  simp only [Function.comp_apply,termEval,pow_add,Finset.prod_mul_distrib,h]
  ring

def sixth (p : Fin 11 → List Term) := p 6++multiple 2 (p 4)
def seventh (p : Fin 11 → List Term) :=
  p 7++multiple 2 (sixth p)++multiple 2 (p 5)++multiple (-3) (p 4)++
    multiple 2 (variableTimes 2 (p 4))

def triangular (main : Bool) (p : Fin 11 → List Term) : Fin 11 → List Term :=
  ![p 0,p 1,p 2,p 3,p 4,p 5,sixth p,
    if main then seventh p++variableTimes 8 (p 0) else seventh p,
    p 8,p 9,if main then p 10++multiple (-3) (p 9)++multiple (-3) (p 8) else p 10]

theorem triangular_zero (main : Bool) (p : Fin 11 → List Term) (w : Fin 11 → K)
    (e : ∀ j,evalTerms (p j) w=0) : ∀ j,evalTerms (triangular main p j) w=0 := by
  intro j
  have h6 : evalTerms (sixth p) w=0 := by
    rw [sixth,joined,multiplied,e,e,mul_zero,add_zero]
  have h7 : evalTerms (seventh p) w=0 := by
    simp only [seventh,joined,multiplied,raised,e,h6,mul_zero,add_zero]
  fin_cases j
  · exact e 0
  · exact e 1
  · exact e 2
  · exact e 3
  · exact e 4
  · exact e 5
  · exact h6
  · cases main
    · exact h7
    change evalTerms (seventh p++variableTimes 8 (p 0)) w=0
    rw [joined,raised,h7,e,mul_zero,add_zero]
  · exact e 8
  · exact e 9
  · cases main
    · exact e 10
    change evalTerms (p 10++multiple (-3) (p 9)++multiple (-3) (p 8)) w=0
    simp only [joined,multiplied,e,mul_zero,add_zero]

#print axioms joined
#print axioms multiplied
#print axioms raised
#print axioms triangular_zero
end
end MultiplicationBudget.BReflection.Balanced.Central
