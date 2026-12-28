module

public import AQuadric.Correction

/-! A-QUADRIC-INFINITY. Coefficient 9 of the scaled residual, including its lower readout correction where required. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

namespace Input
variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (d : Input 𝕜) (x : Point 𝕜)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem row9 : d.r9 x - d.D9*d.r12 x = d.κ*(d.Gu x + d.κ*d.S 14*d.E0 x) := by
  simp only [D9, E0, Gu, constraint, conic, T, du, axis, cUL, cULL, cULW, cUU, cUW, middle, B, mixed, D10, offset, A, M, q, r12, F10, F3, D3, F5, D5, F6, D6, F7, D7, F8, D8, F9, J0_eq, J1_eq, J2_eq, J3_eq, J4_eq, J5_eq, J6_eq, J8_eq, L, Q2_eq, Z3, Z5, Z6, r9, Q1_eq, rU]
  ring

end Input

end
end MultiplicationBudget.AQuadric
