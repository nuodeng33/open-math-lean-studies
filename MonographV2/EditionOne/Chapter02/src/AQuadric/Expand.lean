module

public import AQuadric.Remainder

/-! A-QUADRIC-INFINITY. Coefficient supports for the two polynomials whose squares enter the residual. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

namespace Input

open Polynomial
variable {𝕜 : Type*} [Field 𝕜] (d : Input 𝕜) (x : Point 𝕜)

lemma delta_expand :
    d.delta x = C (d.J8/2)*X^8+C (d.J6/2)*X^6+C (d.J5/2)*X^5+C (d.J4 x/2)*X^4+
      C (d.J3/2)*X^3+C (d.J2 x/2)*X^2+C (d.J1 x/2)*X^1+C (d.J0 x/2+x.g-d.κ^3/8)*X^0 := by
  simp only [delta,registerJ,div_eq_mul_inv,map_add,map_sub,map_mul,map_one]
  ring

lemma difference_expand :
    d.difference x = C (d.κ*d.F12)*X^12+C (d.κ*d.F10)*X^10+C (d.κ*d.F9)*X^9+
      C (d.κ*d.F8 x)*X^8+C (d.κ*d.F7)*X^7+C (d.κ*d.F6 x)*X^6+C (d.κ*d.F5 x)*X^5+
      C x.g*X^4+C (d.κ*d.F3 x)*X^3+C (d.Q2 x)*X^2+C (d.Q1 x)*X^1 := by
  simp only [difference,registerF,registerQ,map_mul]
  ring

end Input

end
end MultiplicationBudget.AQuadric
