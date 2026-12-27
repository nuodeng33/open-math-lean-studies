import FirstPoleTiedEndTurn

/-! The new rows and the reconstructed shifted rows are checked in a common integer monomial basis. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 6800000

open Central
variable {K : Type} [CommRing K]

def collected (l : List Term) := Sparse.normalize (l.map alignedKey)
def agrees (p q : List Term) :=
  p.all digitsOK && q.all digitsOK && decide (collected p=collected q)

theorem small_of_digits {p : List Term} (h : p.all digitsOK=true) : smallDigits p=true := by
  apply List.all_eq_true.mpr
  intro t ht
  have a := List.all_eq_true.mp h t ht
  rw [digitsOK,decide_eq_true_eq] at a
  apply decide_eq_true
  intro i
  fin_cases i
  · exact a.1
  · exact a.2.1
  · exact a.2.2.1
  · exact a.2.2.2.1
  · exact a.2.2.2.2.1
  · exact a.2.2.2.2.2.1
  · exact a.2.2.2.2.2.2.1
  · exact a.2.2.2.2.2.2.2.1
  · exact a.2.2.2.2.2.2.2.2.1
  · exact a.2.2.2.2.2.2.2.2.2.1
  · exact a.2.2.2.2.2.2.2.2.2.2
  · exact Nat.zero_lt_succ _
  · exact Nat.zero_lt_succ _
  · exact Nat.zero_lt_succ _
  · exact Nat.zero_lt_succ _

theorem agree_value {p q : List Term} (h : agrees p q=true) (w : Fin 11 → K) :
    evalTerms p w=evalTerms q w := by
  rw [agrees,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  have e : table p=table q := by
    have z : alignedKey=pair := by funext t; rfl
    simpa only [collected,z,table] using h.2
  rw [←compact_value _ _ (small_of_digits h.1.1),e,compact_value _ _ (small_of_digits h.1.2)]

def liftEnd (i : Fin 9) (p : Fin 9 → List Term) :=
  if i=0 ∨ i=1 ∨ i=4 ∨ i=8 then variableTimes 8 (p i)
  else if i=7 then p 7 ++ multiple 2 (p 4) else p i

#print axioms small_of_digits
#print axioms agree_value
end
end MultiplicationBudget.BReflection.Balanced.Blowup
