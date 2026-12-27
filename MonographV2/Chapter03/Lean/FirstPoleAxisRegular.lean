import FirstPoleAxisSlope
import FirstPoleMidOddPivots

/-! Read the leading entries of the shifted division directly over the residue field. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

open MultiplicationBudget.BReflection.QuarterRank
variable {E : Type} [Field E]

namespace Tangent

namespace Axis
variable (z : Axis E)

open PairRows
variable {z} {y : Frame E} {x : E}

structure Aligned (z : Axis E) (y : Frame E) (x : E) : Prop where
  theta : z.theta=0
  slope : y.g.coeff 1=z.V.coeff 3-z.W.coeff 1
  slope' : y.f.coeff 0=z.d.coeff 2-z.k.coeff 0
  octic : y.b=z.V-C x*y.g
  octic' : y.r=z.d-C x*y.f
  lower : y.q=z.L-C x*(y.b-z.W*y.g)
  lower' : y.h=z.h-C x*(y.r-(z.k*y.g+z.W*y.f))

namespace Aligned
variable (a : Aligned z y x)

include a in
theorem leading :
    y.b.coeff 3=z.V.coeff 3 ∧ y.r.coeff 2=z.d.coeff 2 ∧ y.r.coeff 1=z.d.coeff 1 ∧ y.q.coeff 3=z.L.coeff 3 ∧ y.h.coeff 2=z.h.coeff 2 ∧ y.h.coeff 1=z.h.coeff 1 := by
  have b : y.b.coeff 3=z.V.coeff 3 := by
    rw [a.octic,coeff_sub,coeff_C_mul,coeff_eq_zero_above y.dg (by decide),mul_zero,sub_zero]
  have r : y.r.coeff 2=z.d.coeff 2 := by
    rw [a.octic',coeff_sub,coeff_C_mul,coeff_eq_zero_above y.df (by decide),mul_zero,sub_zero]
  have t : y.r.coeff 1=z.d.coeff 1 := by
    rw [a.octic',coeff_sub,coeff_C_mul,coeff_eq_zero_above y.df (by decide),mul_zero,sub_zero]
  refine ⟨b,r,t,?_,?_,?_⟩
  · rw [a.lower,coeff_sub,coeff_C_mul,coeff_sub,b,PairRows.slot3,z.toFront.w2,y.g2,a.slope,
      coeff_eq_zero_above z.dw.le (by decide : 2 < 3),coeff_eq_zero_above y.dg (by decide : 2 < 3)]
    ring
  · rw [a.lower',coeff_sub,coeff_C_mul,coeff_sub,coeff_add,r,PairRows.slot2,PairRows.slot2,z.toFront.w2,
      y.g2,a.slope',coeff_eq_zero_above z.dk (by decide : 0 < 1),coeff_eq_zero_above z.dk (by decide : 0 < 2),
      coeff_eq_zero_above y.df (by decide : 0 < 1),coeff_eq_zero_above y.df (by decide : 0 < 2)]
    ring
  rw [a.lower',coeff_sub,coeff_C_mul,coeff_sub,coeff_add,t,PairRows.slot1,PairRows.slot1,a.slope,a.slope',
    coeff_eq_zero_above z.dk (by decide : 0 < 1),coeff_eq_zero_above y.df (by decide : 0 < 1)]
  have e := a.theta
  unfold Axis.theta at e
  linear_combination -x*e

include a in
theorem next : z.h.coeff 1=z.W.coeff 1*z.h.coeff 2+z.k.coeff 0*z.L.coeff 3 := by
  obtain ⟨b,r,_,q,h,j⟩ := a.leading
  have e := y.next_odd
  rw [←y.u_one,←y.v_zero,a.slope,a.slope',b,r,q,h,j] at e
  linear_combination e

#print axioms leading
#print axioms next
end Aligned
end Axis
end Tangent
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
