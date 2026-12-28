module
public import NineBranches
public import NineResult0
public import NineResult1
public import NineResult2
public import NineResult3
public import NineResult4
public import NineResult5
public import NineResult6
public import NineResult7
public import NineResult8

/-! The nine boxes give strict separation of the fourth-degree coefficient.
The real points and their continuation require no algebraic root choices. -/
@[expose] public section
namespace MultiplicationBudget.Nine
open Polynomial OrderedB
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 48000
set_option exponentiation.threshold 1024

def centres : Fin 9 → ZVec :=
  ![Witness0.centre,
    Witness1.centre,
    Witness2.centre,
    Witness3.centre,
    Witness4.centre,
    Witness5.centre,
    Witness6.centre,
    Witness7.centre,
    Witness8.centre]

theorem nine_boxes : NineBoxes centres := by
  constructor
  · intro i
    fin_cases i
    · exact ⟨_,_,_,Witness0.checked⟩
    · exact ⟨_,_,_,Witness1.checked⟩
    · exact ⟨_,_,_,Witness2.checked⟩
    · exact ⟨_,_,_,Witness3.checked⟩
    · exact ⟨_,_,_,Witness4.checked⟩
    · exact ⟨_,_,_,Witness5.checked⟩
    · exact ⟨_,_,_,Witness6.checked⟩
    · exact ⟨_,_,_,Witness7.checked⟩
    · exact ⟨_,_,_,Witness8.checked⟩
  · decide +kernel

theorem nine_analytic :
    ∃ (u : Fin 9 → Space → Vec) (ε : ℝ), 0 < ε ∧ (∀ i, AnalyticAt ℝ (u i) origin) ∧
      ∀ (s : ℝ) (y : Vec), |s| < ε → ‖y - label‖ < ε →
        Solutions (s,y) (fun i => u i (s,y)) :=
  nine_boxes.analytic_family

#print axioms nine_boxes
#print axioms nine_analytic
end
end MultiplicationBudget.Nine
