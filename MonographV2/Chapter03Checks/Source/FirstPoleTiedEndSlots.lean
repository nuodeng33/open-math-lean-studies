import FirstPoleTiedEndExpand

/-! The unit pivot contributes four rows with a common reciprocal factor. The remaining triangular subtraction uses one of those four. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 8000000

open Central
variable {K : Type} [Field K]

theorem remove_lift (v : Fin 11 → K) (h : v 8≠0) (p : Fin 9 → List Term)
    (eq : ∀ i,evalTerms (liftEnd i p) v=0) : ∀ i,evalTerms (p i) v=0 := by
  have early (i : Fin 9) (hi : i=0 ∨ i=1 ∨ i=4 ∨ i=8) : evalTerms (p i) v=0 := by
    have a := eq i
    rw [liftEnd,ite_eq_left hi,raised] at a
    exact (mul_eq_zero.mp a).resolve_left h
  intro i
  by_cases hi : i=0 ∨ i=1 ∨ i=4 ∨ i=8
  · exact early i hi
  have a := eq i
  rw [liftEnd,ite_eq_right hi] at a
  by_cases hj : i=7
  · subst i
    rw [ite_eq_left rfl,joined,multiplied,early 4 (by decide),mul_zero,add_zero] at a
    exact a
  rwa [ite_eq_right hj] at a

def reducedList (p : Fin 11 → List Term) : Fin 9 → List Term :=
  ![p 0,p 4,p 5,p 6,p 7++variableTimes 8 (p 0),p 8,p 9,
    p 10++multiple (-3) (p 8)++multiple (-3) (p 9),
    variableTimes 4 (p 1)++multiple (-1) (variableTimes 3 (p 2))]

theorem reduce_zero (w : Fin 11 → K) (p : Fin 11 → List Term)
    (eq : ∀ i,evalTerms (p i) w=0) : ∀ i,evalTerms (reducedList p i) w=0 := by
  intro i
  fin_cases i
  · exact eq 0
  · exact eq 4
  · exact eq 5
  · exact eq 6
  · change evalTerms (p 7++variableTimes 8 (p 0)) w=0
    rw [joined,raised,eq,eq,mul_zero,add_zero]
  · exact eq 8
  · exact eq 9
  · change evalTerms (p 10++multiple (-3) (p 8)++multiple (-3) (p 9)) w=0
    simp only [joined,multiplied,eq,mul_zero,add_zero]
  · change evalTerms (variableTimes 4 (p 1)++multiple (-1) (variableTimes 3 (p 2))) w=0
    simp only [joined,multiplied,raised,eq,mul_zero,add_zero]

#print axioms reduce_zero
#print axioms remove_lift
end
end MultiplicationBudget.BReflection.Balanced.Blowup
