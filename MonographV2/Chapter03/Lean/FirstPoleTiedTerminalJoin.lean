import FirstPoleTiedTerminalRow0
import FirstPoleTiedTerminalRow1
import FirstPoleTiedTerminalRow2
import FirstPoleTiedTerminalRow3
import FirstPoleTiedTerminalRow4
import FirstPoleTiedTerminalRow5

/-! The original equations force all nine transformed polynomials to vanish. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 12000000

variable {K : Type} [Field K]

theorem bounded_end (i : Fin 9) : endReady (reducedList topTable i)=true := by
  fin_cases i
  · exact lower0
  · exact lower1
  · exact lower2
  · exact lower3
  · exact lower4
  · exact lower5
  · exact lower6
  · exact lower7
  · exact lower8

theorem collected_end (i : Fin 9) : agrees ((reducedList topTable i).map endTerm)
    (liftEnd i endRows)=true := by
  fin_cases i
  · exact agree0
  · exact agree1
  · exact agree2
  · exact agree3
  · exact agree4
  · exact agree5
  · exact agree6
  · exact agree7
  · exact agree8

theorem end_equations (w : Fin 11 → K) (t : w 6=1) (n : w 8≠0)
    (eq : ∀ i,evalTerms (topTable i) w=0) :
    ∀ i,evalTerms (endRows i) (endPoint w)=0 := by
  refine remove_lift (endPoint w) (inv_ne_zero n) endRows ?_
  intro i
  rw [←agree_value (collected_end i)]
  exact end_zero w t n _ (bounded_end i) (reduce_zero w _ eq i)

#print axioms bounded_end
#print axioms collected_end
#print axioms end_equations
end
end MultiplicationBudget.BReflection.Balanced.Blowup
