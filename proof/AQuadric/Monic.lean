module

public import AQuadric.Potential

/-! A-QUADRIC-INFINITY. Explicit expansion of the principal quotient. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

namespace Input
variable {𝕜 : Type*} [Field 𝕜] (d : Input 𝕜) (x : Point 𝕜)

set_option maxHeartbeats 2500000 in
lemma J8_eq : (d.J8) =
    d.κ^2 := by
  simp only [J8, F12]

set_option maxHeartbeats 2500000 in
lemma J6_eq : (d.J6) =
    d.κ^2*(d.S 14) - 2*d.κ^2*d.a := by
  simp only [J6, F10, D10, F12, J8]
  ring

set_option maxHeartbeats 2500000 in
lemma J5_eq : (d.J5) =
    d.κ^2*(d.S 13) - 2*d.κ^2*d.b := by
  simp only [J5, F12, F9, D9, J8]
  ring

set_option maxHeartbeats 2500000 in
lemma J4_eq : (d.J4 x) =
    d.κ^2*(d.S 12) - 2*d.κ^2*(d.S 14)*d.a + 3*d.κ^2*d.a^2 - 2*d.κ*x.l := by
  simp only [J4, F10, D10, F12, F8, D8, J6, J8]
  ring

set_option maxHeartbeats 2500000 in
lemma J3_eq : (d.J3) =
    d.κ^2*(d.S 11) - 2*d.κ^2*(d.S 13)*d.a - 2*d.κ^2*(d.S 14)*d.b + 6*d.κ^2*d.a*d.b := by
  simp only [J3, F10, D10, F12, F7, D7, F9, D9, J5, J6, J8]
  ring

set_option maxHeartbeats 2500000 in
lemma J2_eq : (d.J2 x) =
    d.κ^2*(d.S 10) - 2*d.κ^2*(d.S 12)*d.a - 2*d.κ^2*(d.S 13)*d.b + 3*d.κ^2*(d.S 14)*d.a^2 -
    4*d.κ^2*d.a^3 + 3*d.κ^2*d.b^2 - 2*d.κ*(d.S 14)*x.l + 6*d.κ*d.a*x.l + 2*d.κ*x.u := by
  simp only [J2, F10, D10, F12, F6, D6, F8, D8, F9, D9, J4, J5, J6, J8, Z6]
  ring

set_option maxHeartbeats 2500000 in
lemma J1_eq : (d.J1 x) =
    -2*d.κ^2*(d.S 11)*d.a - 2*d.κ^2*(d.S 12)*d.b + 3*d.κ^2*(d.S 13)*d.a^2 +
    6*d.κ^2*(d.S 14)*d.a*d.b + d.κ^2*(d.S 9) - 12*d.κ^2*d.a^2*d.b - 2*d.κ*(d.S 13)*x.l +
    6*d.κ*d.b*x.l + 2*d.κ*x.w := by
  simp only [J1, F10, D10, F12, F5, D5, F7, D7, F8, D8, F9, D9, J3, J4, J5, J6, J8, Z5]
  ring

set_option maxHeartbeats 2500000 in
lemma J0_eq : (d.J0 x) =
    d.κ^2*(d.S 12)*d.a^2 + 2*d.κ^2*(d.S 13)*d.a*d.b - 2*d.κ^2*(d.S 14)*d.a^3 +
    d.κ^2*(d.S 14)*d.b^2 - d.κ^2*(d.S 8) + 3*d.κ^2*d.a^4 - 6*d.κ^2*d.a*d.b^2 +
    2*d.κ*(d.S 14)*d.a*x.l - 6*d.κ*d.a^2*x.l - 2*d.κ*d.a*x.u + x.l^2 := by
  simp only [J0, F10, D10, F6, D6, F7, D7, F8, D8, F9, D9, J2, F12, J3, J4, J5, J6, J8, Z6]
  ring

end Input

end
end MultiplicationBudget.AQuadric
