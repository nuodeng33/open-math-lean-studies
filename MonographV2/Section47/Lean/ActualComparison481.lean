import ActualLES481
import LiftLayer481
import PointDetect481

/-! Connect the actual covering to the relative skeleta. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set CategoryTheory CategoryTheory.Limits
noncomputable section

theorem finite_basePlane_fiber (x : Plane) : (basePlane ⁻¹' {x}).Finite := by
  obtain ⟨v, w, _, h⟩ := basePlane_exactly_two x
  have e : basePlane ⁻¹' {x} = ({v, w} : Set SheetSpace) := by
    ext y
    exact h y
  rw [e]
  exact (finite_singleton w).insert v

variable {Y T : ℕ → Set Plane} (h : Filtration481 (X := Plane) lowerDrop 25 Y T)
include h

theorem upper_filtration : Filtration481 (X := SheetSpace) upperDrop 25
    (fun k => basePlane ⁻¹' Y k) (fun k => basePlane ⁻¹' T k) :=
  filtration_upstairs basePlane_isCoveringMap finite_basePlane_fiber h

theorem base_vanishes_of_filtration : baseVanishing :=
  vanishes_above coeff h 26 (by decide)

theorem integral_comparison_of_filtration : comparisonGoal :=
  comparison_of_vanishing (base_vanishes_of_filtration h)

theorem quotient_map_surjective_of_filtration : Function.Surjective toTwisted :=
  toTwisted_surj_of_vanishing (base_vanishes_of_filtration h)

#print axioms finite_basePlane_fiber
#print axioms upper_filtration
#print axioms base_vanishes_of_filtration
#print axioms integral_comparison_of_filtration
#print axioms quotient_map_surjective_of_filtration
end
end MultiplicationBudget.DropUnion.Twisted481
