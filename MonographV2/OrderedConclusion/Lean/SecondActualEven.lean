import SecondActualBoundaryCertified
import SecondPoleLinkPeakDirection193
import SecondPoleLinkPeakDirectionParity

/-! Parity of the mass on the original second pencil. -/
namespace MultiplicationBudget.BReflection.Semilinear

open SecondPole.Directional MultiplicationBudget.StagesB MF25.BGenericSquare
set_option maxRecDepth 62000
set_option maxHeartbeats 8000000

theorem second_mass_even : ∀ j, Even (I₂ j) :=
  I₂_even_of_direction_certificates Pending.certificate Chart31.axis193

theorem d0_even : Even (Module.finrank (K actualG0Family) (L 31)) := by
  obtain ⟨j, hj⟩ := actualSecond_original_mass
  change Module.finrank (K actualG0Family) (L 31) % 2 =
    (Module.finrank (K MF25.BQuarterTwist.actualHFamily) (L 31) + I₂ j) % 2 at hj
  exact Nat.even_iff.mpr (hj.trans (Nat.even_iff.mp (PencilTwist.d00_even.add (second_mass_even j))))

#print axioms second_mass_even
#print axioms d0_even
end MultiplicationBudget.BReflection.Semilinear
