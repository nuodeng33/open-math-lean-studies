module
public import NineBranches
public import NineOrderedLift

/-! Full regularity at the nine distinct ordered real representations.
A single threshold works for both signs of the parameter. -/
@[expose] public section
namespace MultiplicationBudget.Nine
open Polynomial OrderedB
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 48000
set_option exponentiation.threshold 1024

def RawRegular (w : Slots ℝ) : Prop :=
  (fderiv ℝ (fun g : Slots ℝ => vec (raw g)) w).IsInvertible

theorem NineBoxes.representations {c : Fin 9 → ZVec} (b : NineBoxes c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, s ≠ 0 → |s| < ε → ∀ y : Vec, ‖y - label‖ < ε →
      ∃ g : Fin 9 → Slots ℝ, Function.Injective g ∧ StrictMono (fun i => readBack (g i) 3) ∧
        ∀ i, raw (g i) = curve s y ∧ RawRegular (g i) := by
  obtain ⟨u,ε,he,_,a⟩ := b.analytic_family
  refine ⟨ε,he,fun s h hs y hy => ?_⟩
  obtain ⟨order,valid,separate⟩ := a s y hs hy
  refine ⟨fun i => realize (input s (u i (s,y))),separate h,?_,?_⟩
  · have back (i) : readBack (realize (input s (u i (s,y)))) 3 = u i (s,y) 3 :=
      (congrFun (((valid i).2.2.2 h).1) 3).trans (fourth_slot _ _)
    intro i j hij
    dsimp only
    rw [back,back]
    exact order hij
  intro i
  exact ⟨((valid i).2.2.2 h).2,ordered_regular h (valid i).2.1 (valid i).2.2.1⟩

#print axioms NineBoxes.representations
end
end MultiplicationBudget.Nine
