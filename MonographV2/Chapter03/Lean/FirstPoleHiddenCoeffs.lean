import FirstPoleHeadEquations

/-! Solve the top triangular system in characteristic zero without
normalizing the leading odd entry. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2150000
set_option maxRecDepth 20000

open MultiplicationBudget.BReflection.QuarterRank
variable {E : Type} [Field E] [CharZero E]

namespace Tangent.Front
variable (z : Front E)

theorem first_odd :
    z.k.coeff 0= -3*z.d.coeff 2/2 := by
  have a := z.row8
  rw [z.odd4] at a
  linear_combination a/2

theorem second_odd :
    z.d.coeff 1=(z.V.coeff 3-z.W.coeff 1)*z.d.coeff 2 := by
  have a := z.row7
  rw [z.even5,z.odd3,z.odd4,z.first_odd] at a
  linear_combination a/3

theorem third_odd :
    z.d.coeff 0=z.d.coeff 2*(-z.V.coeff 3*z.W.coeff 1+
      z.V.coeff 2-z.W.coeff 0+z.W.coeff 1^2)-2*z.h.coeff 2/3 := by
  have a := z.row6
  rw [z.even5,z.even4,z.odd2,z.odd3,z.odd4,z.second_odd,z.first_odd] at a
  linear_combination a/3

def intercept (A C D k M : E) := A*M-A*k^2+C*k-D-2*M*k+k^3

theorem top_remainder :
    z.J.coeff 5= -3*z.d.coeff 2*
      intercept (z.V.coeff 3) (z.V.coeff 2) (z.V.coeff 1) (z.W.coeff 1) (z.W.coeff 0)
      -z.d.coeff 2*z.L.coeff 3+2*z.h.coeff 2*z.W.coeff 1-2*z.h.coeff 1 := by
  have a := z.row5
  rw [z.even5,z.even4,z.even3,z.odd1,z.odd2,z.odd3,z.odd4,
    z.third_odd,z.second_odd,z.first_odd] at a
  unfold intercept
  linear_combination a

theorem leading_slope :
    z.d.coeff 1-z.V.coeff 3*z.k.coeff 0-z.d.coeff 2*z.W.coeff 1+
      2*z.W.coeff 1*z.k.coeff 0=5/2*z.d.coeff 2*(z.V.coeff 3-2*z.W.coeff 1) := by
  rw [z.first_odd,z.second_odd]
  ring

#print axioms first_odd
#print axioms third_odd
#print axioms top_remainder
#print axioms leading_slope
end Tangent.Front
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
