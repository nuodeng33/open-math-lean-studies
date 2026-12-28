module

public import TenB.Published
public import NinePublished
public import PencilTwist.Conclude
public import BQuarterActualLink.OriginalDegree

@[expose] public section
set_option maxRecDepth 48000
set_option maxHeartbeats 4800000

namespace MultiplicationBudget.Book03
open OrderedB Nine
noncomputable section

/-- Fourth recovered coordinate written directly in the original
33 ordered slots. Indices start at zero. -/
def fourth (g : Slots ℝ) : ℝ :=
  g 8 * (g 2 * g 3) + g 7 * (g 1 * (g 2 + g 3) + g 3) +
    g 8 * g 5 + g 24 * ((g 1 + 1) * g 1) + g 23

theorem fourth_eq (g : Slots ℝ) : fourth g = Nine.readBack g 3 := by
  rfl

/-- The nine regular lifts have strictly increasing fourth recovered
coordinates. The same tolerance works for both signs of the parameter. -/
theorem ordered_nine_nearby_labels :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, s ≠ 0 → |s| < ε → ∀ y : Vec, ‖y - Nine.label‖ < ε →
      ∃ g : Fin 9 → Slots ℝ, Function.Injective g ∧ StrictMono (fun i => fourth (g i)) ∧
        ∀ i, raw (g i) = curve s y ∧ RawRegular (g i) := by
  simpa only [fourth_eq] using Nine.nine_nearby_labels

end
end MultiplicationBudget.Book03

#print axioms MultiplicationBudget.OrderedB.family_independent
#print axioms MultiplicationBudget.OrderedB.degree_finite
#print axioms MultiplicationBudget.OrderedB.degree_positive
#print axioms MultiplicationBudget.OrderedB.raw_budget
#print axioms MultiplicationBudget.ReflectionB.generic_degree
#print axioms MultiplicationBudget.ReflectionB.ordinary_generic
#print axioms MultiplicationBudget.TenB.published_ordered_fibers
#print axioms MultiplicationBudget.TenB.ordinary_ten
#print axioms MultiplicationBudget.Book03.ordered_nine_nearby_labels
#print axioms MultiplicationBudget.Nine.original_nine_real
#print axioms MF25.BGenericSquare.originalF_independent
#print axioms MF25.BGenericSquare.originalF_degree_eq_N
#print axioms MF25.BQuarterTwist.actualH_independent
#print axioms MF25.BQuarterTwist.actualH_finite
#print axioms MF25.BQuarterTwist.actualH_degree_positive
#print axioms MultiplicationBudget.PencilTwist.d00_even
