module

public import AQuadric.Monic

/-! A-QUADRIC-INFINITY. The real and complex correction coordinates before taking derivatives. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

namespace Input
variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (d : Input 𝕜) (x : Point 𝕜)

set_option maxHeartbeats 2500000 in
lemma Q2_eq : d.Q2 x =
    d.κ^3*(d.S 14)/8 - d.κ^3*d.a/2 + d.κ^2*(d.S 10)*d.a^2/2 - d.κ^2*(d.S 12)*d.b^2/2 +
    d.κ^2*(d.S 13)*d.a^2*d.b - d.κ^2*(d.S 14)*d.a^4/2 + 2*d.κ^2*(d.S 14)*d.a*d.b^2 +
    d.κ^2*(d.S 6)/2 - d.κ^2*(d.S 8)*d.a + d.κ^2*d.a^5 - 6*d.κ^2*d.a^2*d.b^2 -
    d.κ*(d.R 14)/2 - d.κ*(d.S 13)*d.b*x.l + d.κ*(d.S 14)*d.a^2*x.l - 3*d.κ*d.a^3*x.l -
    d.κ*d.a^2*x.u + 3*d.κ*d.b^2*x.l + d.κ*d.b*x.w - (d.S 14)*x.l^2/2 + d.a*x.g + 2*d.a*x.l^2 + x.l*x.u := by
  simp only [Q2, F5, D5, F6, D6, F7, D7, F8, D8, F9, D9, J0_eq, J1_eq, J2_eq, J3_eq, J4_eq, J5_eq, J6_eq, J8_eq, Z5, Z6]
  ring

set_option maxHeartbeats 2500000 in
lemma Q1_eq : d.Q1 x =
    d.κ^3*(d.S 13)/8 - d.κ^3*d.b/2 + d.κ^2*(d.S 10)*d.a*d.b - d.κ^2*(d.S 11)*d.a^3/2 +
    d.κ^2*(d.S 11)*d.b^2/2 - d.κ^2*(d.S 12)*d.a^2*d.b + d.κ^2*(d.S 13)*d.a^4/2 -
    d.κ^2*(d.S 13)*d.a*d.b^2/2 + d.κ^2*(d.S 14)*d.a^3*d.b + d.κ^2*(d.S 5)/2 -
    d.κ^2*(d.S 7)*d.a/2 - d.κ^2*(d.S 8)*d.b + d.κ^2*(d.S 9)*d.a^2/2 - d.κ^2*d.a^4*d.b -
    d.κ^2*d.a*d.b^3 - d.κ*(d.R 13)/2 + d.κ*(d.R 15)*(d.S 14)/2 - d.κ*(d.R 15)*d.a/2 +
    d.κ*(d.S 14)*d.a*d.b*x.l - 3*d.κ*d.a^2*d.b*x.l - d.κ*d.a*d.b*x.u - (d.S 13)*x.l^2/2 + d.b*x.g +
    2*d.b*x.l^2 + x.l*x.w := by
  simp only [Q1, F10, D10, F3, D3, F5, D5, F6, D6, F7, D7, F8, D8, J0_eq, J1_eq, J2_eq, J3_eq, J4_eq, J5_eq, J6_eq, J8_eq, L, B, T, Z3, Z5, Z6]
  ring

end Input

end
end MultiplicationBudget.AQuadric
