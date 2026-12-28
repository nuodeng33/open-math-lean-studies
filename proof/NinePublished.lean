module
public import NineSolutions
public import NineConsequences

/-! Full regularity at the nine distinct ordered real representations.
A single threshold works for both signs of the parameter. -/
@[expose] public section
namespace MultiplicationBudget.Nine
open Polynomial OrderedB
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 48000
set_option exponentiation.threshold 1024

theorem nine_nearby_labels :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, s ≠ 0 → |s| < ε → ∀ y : Vec, ‖y - label‖ < ε →
      ∃ g : Fin 9 → Slots ℝ, Function.Injective g ∧ StrictMono (fun i => readBack (g i) 3) ∧
        ∀ i, raw (g i) = curve s y ∧ RawRegular (g i) :=
  nine_boxes.representations

theorem original_nine_real :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, 0 < |s| → |s| < ε →
      ∃ g : Fin 9 → Slots ℝ, Function.Injective g ∧
        ∀ i, raw (g i) = curve s label ∧ RawRegular (g i) := by
  obtain ⟨ε,he,h⟩ := nine_nearby_labels
  refine ⟨ε,he,fun s ht hs => ?_⟩
  obtain ⟨g,hg,_,w⟩ := h s (abs_pos.mp ht) hs label (by simpa only [sub_self,norm_zero] using he)
  exact ⟨g,hg,w⟩

#print axioms nine_nearby_labels
#print axioms original_nine_real
end
end MultiplicationBudget.Nine
