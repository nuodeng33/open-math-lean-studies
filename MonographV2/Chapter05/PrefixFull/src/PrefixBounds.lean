import PrefixFloors
import PrefixTenBound
import PrefixWindowProof
import PrefixWindows.M11L109H12.Group011
open MultiplicationBudget.AlgebraicBoundary
namespace MF25.PrefixFreedom
open Screen
noncomputable section

theorem algebraic_ceiling :
    D 6 ≤ 32 ∧ D 7 ≤ 44 ∧ D 8 ≤ 56 ∧ D 9 ≤ 72 ∧ D 10 ≤ 88 ∧ D 11 ≤ 108 := by
  have h11 := WindowProof.upper_eleven Window11.checked
  exact ⟨D_six.le,D_seven_le44,D_eight_le56,D_nine_le72,D_ten_le88,h11⟩

#print axioms algebraic_ceiling
end
end MF25.PrefixFreedom
