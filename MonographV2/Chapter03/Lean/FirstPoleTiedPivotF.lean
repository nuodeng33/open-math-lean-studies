import FirstPoleTiedFacesF
import FirstPoleTiedPriorityS
import FirstPoleTiedFrameWeights
import FirstPoleTiedPins

/-! The pivot of the first scale is g. The last seven equations are independent of four early coordinates. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 32000000

variable {K : Type} [Field K] [CharP K 31]

def wipe : Fin 11 → Bool := ![true,true,false,true,false,false,false,true,false,false,false]
def clearEarly (y : Fin 11 → K) : Fin 11 → K := ![0,0,y 2,0,y 4,y 5,y 6,0,y 8,y 9,y 10]

theorem unusedEarly (j : Fin 7) : avoids wipe (esInitial j)=true := by
  fin_cases j <;> decide +kernel
#print axioms unusedEarly

theorem force_g {k : Fin 10} {y : Fin 11 → K}
    (h : Reduced esW esRows esL esIdx esFixed k y) :
    k=5 ∧ y 0=7 ∧ y 1= -7 ∧ y 3=4 := by
  have e5 : y 5=1 := by simpa [esFixed] using h.fixed 5 rfl
  obtain ⟨a,b,f,g⟩ := proportions y e5 h.eq
  have tail : ∀ j,evalTerms (esInitial j) (clearEarly y)=0 := by
    intro j
    rw [erase_unused wipe _ (unusedEarly j) y (clearEarly y) (by
      intro i hi
      fin_cases i <;> first | rfl | contradiction)]
    exact h.eq (lastRow j)
  have zero : 5<k → y 0=0 ∧ y 1=0 ∧ y 3=0 ∧ y 7=0 := by
    intro hlt
    have z : y 4=0 := h.before 5 hlt
    have hp : (31:K)=0 := CharP.cast_eq_zero K 31
    have e : 8*y 7=0 := g.symm.trans z
    have z7 : y 7=0 := by linear_combination 4*e-y 7*hp
    simp [a,b,f,z,z7]
  fin_cases k
  · exact (reject_esd (clearEarly y) rfl rfl h.chosen rfl e5 rfl tail).elim
  · exact (reject_est (clearEarly y) rfl rfl (h.before 0 (by decide)) rfl e5 h.chosen rfl tail).elim
  · exact (reject_esc (clearEarly y) rfl rfl (h.before 0 (by decide)) rfl e5 (h.before 1 (by decide)) rfl h.chosen tail).elim
  · exact (reject_ess (clearEarly y) rfl rfl (h.before 0 (by decide)) rfl e5 (h.before 1 (by decide)) rfl (h.before 2 (by decide)) h.chosen tail).elim
  · exact (reject_esr (clearEarly y) rfl rfl (h.before 0 (by decide)) rfl e5 (h.before 1 (by decide)) rfl (h.before 2 (by decide)) (h.before 3 (by decide)) h.chosen tail).elim
  · have eg : y 4=1 := h.chosen
    exact ⟨rfl,by simpa [eg] using a,by simpa [eg] using b,by simpa [eg] using f⟩
  · exact (zero_ne_one ((zero (by decide)).1.symm.trans h.chosen)).elim
  · exact (zero_ne_one ((zero (by decide)).2.1.symm.trans h.chosen)).elim
  · exact (zero_ne_one ((zero (by decide)).2.2.1.symm.trans h.chosen)).elim
  · exact (zero_ne_one ((zero (by decide)).2.2.2.symm.trans h.chosen)).elim

#print axioms force_g
end
end MultiplicationBudget.BReflection.Balanced.Blowup
