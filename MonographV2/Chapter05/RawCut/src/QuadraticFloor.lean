import BudgetAsymptotics.Quadratic

namespace MultiplicationBudget.BudgetAsymptotics.Circuit
open Polynomial AlgebraicBoundary

theorem floor_block_size (m : ℕ) :
    (m+2)^2/4 = (m/2+1)*((m+1)/2+1) := by
  rcases Nat.mod_two_eq_zero_or_one m with even|odd
  · have hm : m=2*(m/2) := by omega
    have hi : (m+1)/2=m/2 := by omega
    rw [hi]
    suffices (m+2)^2 = 4*((m/2+1)*(m/2+1)) by omega
    conv_lhs => rw [hm]
    ring
  · have hm : m=2*(m/2)+1 := by omega
    have hi : (m+1)/2=m/2+1 := by omega
    rw [hi]
    suffices (m+2)^2 = 4*((m/2+1)*(m/2+1+1))+1 by omega
    conv_lhs => rw [hm]
    ring

/-- The endpoint includes zero budget and the highest coefficient of the
leading block. -/
theorem rectangular_floor (m : ℕ) : Through m ((m+2)^2/4) := by
  rw [floor_block_size]
  exact quadratic_through m

#print axioms rectangular_floor
end MultiplicationBudget.BudgetAsymptotics.Circuit
