module

public import AQuadric.Correction

/-! A-QUADRIC-INFINITY. Coefficient 7 of the scaled residual, including its lower readout correction where required. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

namespace Input
variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (d : Input 𝕜) (x : Point 𝕜)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem row7 : d.r7 x - d.D7*d.r12 x =
    d.κ*(-d.Gl x + d.κ*(d.S 12-2*d.a*d.S 14)*d.E0 x +
      2*d.b*d.Gw x + 2*d.a*(d.Gu x+d.κ*d.S 14*d.E0 x)) := by
  simp only [D7, E0, Gl, Gu, Gw, constraint, conic, T, dl, cLL, cLLL, cUL, cULL, cULW, cWL, cWLL, du, axis, cUU, cUW, dw, middle, B, mixed, D10, normal, offset, A, M, p, q, r12, F10, F3, D3, F5, D5, F6, D6, F7, F8, D8, F9, D9, J0_eq, J1_eq, J2_eq, J3_eq, J4_eq, J5_eq, J6_eq, J8_eq, L, Q2_eq, Z3, Z5, Z6, r7, Q1_eq, rL, rU, rW]
  ring

end Input

end
end MultiplicationBudget.AQuadric
