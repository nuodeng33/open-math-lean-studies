import FirstPoleAxisSwitch
import FirstPoleAxisOrdinary
import FirstPoleAxisSweep
import FirstPoleAxisConstraints
import FirstPoleAxisLowest

/-! Both comparisons of the scaled coefficients now refer to the same two axis directions and the same sixteen labels. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000


variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K}
    {x : AffineB.Fiber (target K dst₁)} {c ω : K} {z : Tangent.Axis (ResidueField A)}

namespace Tangent.Link
variable (a : Link A x c ω z)


include a in
theorem exclusion [CharZero (ResidueField A)] (ind : z.independent)
    (dir : z.d.coeff 2= -2 ∨ z.d.coeff 2=0 ∧ z.h.coeff 2=1) : False := by
  have excluded (t : z.Dominant) : False := z.dominant_exclusion t ind dir
  let w := origInput x.val
  let α := (w.c-c)*w.x
  let p := (w.c-c)*beta x.val
  rcases lt_or_ge 1 (A.valuation w.x) with hx|hx
  · exact excluded (a.upper_slope hx)
  rcases lt_or_ge 1 (A.valuation w.u) with hu|hu
  · exact excluded (a.upper_constant hx hu)
  have prod (ha : 1<A.valuation α) (hb : A.valuation p≤A.valuation α) : False := by
    obtain ⟨_,y⟩ := a.slope_dominates hx ha hb
    exact excluded y.force
  rcases lt_or_ge 1 (A.valuation p) with hp|hp
  · rcases lt_or_ge (A.valuation α) (A.valuation p) with h|h
    · exact excluded (a.constant_dominates hu hp h)
    exact prod (hp.trans_le h) h
  rcases lt_or_ge 1 (A.valuation α) with ha|ha
  · exact prod ha (hp.trans ha.le)
  obtain ⟨u⟩ := a.quiet ha hp
  exact z.quiet_exclusion u ind dir

#print axioms exclusion
end Tangent.Link
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
