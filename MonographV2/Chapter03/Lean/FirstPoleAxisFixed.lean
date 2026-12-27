import FirstPoleAxisFront
import FirstPoleOrdinaryChoose

/-! The constant and linear slots of the odd remainder are fixed by the high equations. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

open MultiplicationBudget.BReflection.QuarterRank
variable {E : Type} [Field E] [CharZero E]

namespace Tangent

namespace Axis
variable (z : Axis E)

theorem n_slot :
    z.h.coeff 1= -3*z.d.coeff 2*z.toFront.G₀/2-z.d.coeff 2*z.L.coeff 3/2+z.h.coeff 2*z.W.coeff 1 := by
  have a := z.toFront.top_remainder
  rw [coeff_eq_zero_above z.smallJ (by decide : 2 < 5)] at a
  unfold Front.G₀
  linear_combination a/2

theorem m_slot :
    z.h.coeff 0= -z.d.coeff 2/2*(-3*z.V.coeff 3*z.W.coeff 0*z.W.coeff 1+3*z.V.coeff 2*z.W.coeff 0-3*z.V.coeff 0-z.L.coeff 3*z.W.coeff 1+z.L.coeff 2-3*z.W.coeff 0^2+3*z.W.coeff 0*z.W.coeff 1^2)+z.h.coeff 2*z.W.coeff 0 := by
  have a := z.jet4
  rw [z.t2,z.toFront.even3,z.toFront.even4,z.direction0,z.toFront.odd1,
    z.toFront.odd2,z.toFront.odd3,z.toFront.odd4,z.n_slot,z.toFront.third_odd,
    z.toFront.second_odd,z.toFront.first_odd] at a
  unfold Front.G₀ Front.intercept at a
  linear_combination a/2

theorem nontrivial : z.d.coeff 2≠0 ∨ z.h.coeff 2≠0 := by
  by_contra! h
  obtain ⟨b,g⟩ := h
  have n : z.h.coeff 1=0 := by rw [z.n_slot,b,g]; ring
  have m : z.h.coeff 0=0 := by rw [z.m_slot,b,g]; ring
  have d := z.toFront.stays_constant b g n
  apply z.nh
  ext i
  rw [coeff_zero]
  by_cases u : i=0
  · subst i
    rw [z.direction0,z.toFront.third_odd,z.toFront.first_odd,m,b,g]
    ring
  exact coeff_eq_zero_above d.le (Nat.pos_of_ne_zero u)

#print axioms n_slot
#print axioms m_slot
#print axioms nontrivial
end Axis
end Tangent
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
