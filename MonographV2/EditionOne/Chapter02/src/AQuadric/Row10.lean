module

public import AQuadric.Correction

/-! A-QUADRIC-INFINITY. Coefficient 10 of the scaled residual, including its lower readout correction where required. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

namespace Input
variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (d : Input 𝕜) (x : Point 𝕜)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem row10 : d.r10 x - d.D10*d.r12 x = d.κ*d.Gw x := by
  simp only [D10, Gw, dw, cULW, cUW, cWL, cWLL, mixed, p, r10, F3, D3, F5, D5, F6, D6, F7, D7, F8, D8, F9, D9, J0_eq, J1_eq, J2_eq, J3_eq, J4_eq, J5_eq, J6_eq, J8_eq, L, B, Q1_eq, Q2_eq, T, Z3, Z5, Z6, r12, F10, rW]
  ring

end Input

end
end MultiplicationBudget.AQuadric
