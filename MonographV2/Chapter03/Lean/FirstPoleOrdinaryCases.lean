import FirstPoleTangentFront

/-! The first alternative records a pole only in the vertical
direction. At a slope pole two high relations and a rank bound
hold. Both alternatives retain the two displacements. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2150000
set_option maxRecDepth 20000

open MultiplicationBudget.BReflection.QuarterRank
variable {E : Type} [Field E]

namespace Tangent.Front
variable (z : Front E)

def Restricted : Prop :=
  (z.L.coeff 3=0 ∧ z.h.coeff 2=0 ∧ z.h.coeff 1=z.J.coeff 5) ∨
  (z.d.coeff 1=z.V.coeff 3*z.k.coeff 0+z.d.coeff 2*z.W.coeff 1-
      2*z.W.coeff 1*z.k.coeff 0 ∧
   z.h.coeff 1=z.W.coeff 1*z.h.coeff 2+z.k.coeff 0*z.L.coeff 3 ∧
   ((z.V.coeff 3=2*z.W.coeff 1 ∧ z.d.coeff 2=2*z.k.coeff 0) ∨
    ∃ t : E, z.L.coeff 3=t*(z.V.coeff 3-2*z.W.coeff 1) ∧
      z.h.coeff 2=t*(z.d.coeff 2-2*z.k.coeff 0)))

end Tangent.Front
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
