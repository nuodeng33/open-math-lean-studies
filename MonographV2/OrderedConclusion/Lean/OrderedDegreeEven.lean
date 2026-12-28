import FirstPeakActualEven
import SecondActualEven
import OrderedParityInput

/-! Parity for the original ordered map, with both place sums discharged. -/
namespace MultiplicationBudget.BReflection.Semilinear

set_option maxRecDepth 62000
set_option maxHeartbeats 8000000

theorem ordered_chart_parity :
    Even OrderedB.N ∧ ∀ y : OrderedB.Slots ℝ, ReflectionB.Ordinary y →
      Even (Nat.card (ReflectionB.Fiber y)) :=
  parity_of_chart_inputs Balanced.no_tied SecondPole.Directional.Pending.certificate
    SecondPole.Directional.Chart31.axis193

theorem ordered_B_degree_even : Even OrderedB.N :=
  (real_parity_of_pole_masses first_mass_even second_mass_even).1

theorem ordered_B_real_even (y : OrderedB.Slots ℝ) (hy : ReflectionB.Ordinary y) :
    Even (Nat.card (ReflectionB.Fiber y)) :=
  Nat.even_iff.mpr (hy.parity.trans (Nat.even_iff.mp ordered_B_degree_even))

#print axioms ordered_chart_parity
#print axioms ordered_B_degree_even
#print axioms ordered_B_real_even
end MultiplicationBudget.BReflection.Semilinear
