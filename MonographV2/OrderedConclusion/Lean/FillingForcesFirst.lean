import OrderedFillingMass
import SecondActualEven

/-! After the second pencil has been checked, any proposed filling
would force odd mass on the first pencil. -/
namespace MultiplicationBudget.DropUnion
open BReflection.Semilinear

theorem filling_forces_first (hf : FramedBounds ∨ UnframedBounds) :
    ∃ i, Odd (I₁ i) := by
  rcases filling_forces_odd_mass hf with h | ⟨j, hj⟩
  · exact h
  · exact False.elim (Nat.not_odd_iff_even.mpr (second_mass_even j) hj)

#print axioms filling_forces_first
end MultiplicationBudget.DropUnion
