import FirstPoleAxisFixed
import FirstPoleAxisMid

/-! A triangular form of the high equations when the first odd coefficient is nonzero. The final equation is affine in the constant of the octic. -/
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

def r₀ := z.W.coeff 0-z.h.coeff 2/3
def u₀ := z.r₀-z.W.coeff 1^2
def v₀ := z.V.coeff 1-z.V.coeff 2*z.W.coeff 1-(z.V.coeff 3-z.W.coeff 1)*z.u₀

theorem main_k (b : z.d.coeff 2= -2) : z.H.coeff 4=1 ∧ z.H.coeff 3=z.V.coeff 3 ∧ z.H.coeff 2=z.V.coeff 2+z.h.coeff 2/3 := by
  rw [z.toFront.odd4,z.toFront.odd3,z.toFront.odd2,
    z.toFront.second_odd,z.toFront.third_odd,z.toFront.first_odd,b]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem main_low (b : z.d.coeff 2= -2) :
    z.L.coeff 1=z.L.coeff 3*z.u₀+z.L.coeff 2*z.W.coeff 1 := by
  have a := z.jet3
  rw [z.t1,z.t2,z.toFront.even3,z.direction0,z.toFront.odd1,
    z.toFront.odd2,z.toFront.odd3,z.n_slot,z.m_slot,z.toFront.third_odd,
    z.toFront.second_odd,z.toFront.first_odd,b] at a
  unfold Front.G₀ Front.intercept at a
  unfold u₀ r₀
  linear_combination -a/2

theorem main_upper (b : z.d.coeff 2= -2) :
    z.M.coeff 2= -z.P.coeff 4 ∧ z.M.coeff 1=(z.W.coeff 1-z.V.coeff 3)*z.P.coeff 4 := by
  obtain ⟨u,v,_⟩ := z.main_k b
  have m : z.M.coeff 2= -z.P.coeff 4 := by
    have a := z.balance8
    rw [u] at a
    linear_combination -a
  refine ⟨m,?_⟩
  have a := z.balance7
  rw [u,v,z.proj 3 (by decide),z.toFront.even5,m] at a
  linear_combination -a

theorem main_quotient (b : z.d.coeff 2= -2) :
    z.P.coeff 4=2*(z.V.coeff 0*z.W.coeff 0+z.L.coeff 3*z.v₀+z.L.coeff 2*z.r₀) := by
  have a := z.jet2
  rw [z.t1,z.t2,z.direction0,z.toFront.odd1,z.toFront.odd2,z.n_slot,z.m_slot,
    z.toFront.third_odd,z.toFront.second_odd,z.toFront.first_odd,
    z.projOdd,coeff_add,coeff_C_mul,coeff_C,ite_eq_right (by decide),b,
    z.main_low b,(z.main_upper b).1] at a
  unfold Front.G₀ Front.intercept u₀ r₀ at a
  unfold v₀ u₀ r₀
  linear_combination -a

theorem main_residual (b : z.d.coeff 2= -2) :
    z.L.coeff 3*(z.V.coeff 0-z.V.coeff 3*z.v₀+z.r₀*(z.u₀-z.V.coeff 2))+z.L.coeff 2*(z.v₀+z.W.coeff 1*z.r₀)=0 := by
  have a := z.jet1
  rw [z.t1,z.direction0,z.toFront.odd1,z.n_slot,z.m_slot,z.projOdd,coeff_add,
    coeff_C_mul,coeff_C,ite_eq_right (by decide),z.toFront.third_odd,
    z.toFront.second_odd,z.toFront.first_odd,b,z.main_low b,
    (z.main_upper b).2,z.main_quotient b] at a
  unfold Front.G₀ Front.intercept at a
  unfold v₀ u₀ r₀ at a ⊢
  linear_combination a/2

#print axioms main_k
#print axioms main_low
#print axioms main_quotient
#print axioms main_residual
end Axis
end Tangent
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
