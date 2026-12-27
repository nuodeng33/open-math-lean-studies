import FirstPoleAxisFixed
import FirstPoleAxisMid

/-! If the leading variation comes from the lower divisor, the other three nonconstant even coefficients are forced to vanish. -/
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

theorem low_direction (b : z.d.coeff 2=0) (g : z.h.coeff 2=1) :
    z.d.coeff 1=0 ∧ z.d.coeff 0= -2/3 ∧ z.k.coeff 0=0 ∧ z.h.coeff 1=z.W.coeff 1 ∧ z.h.coeff 0=z.W.coeff 0 ∧
    z.H.coeff 4=0 ∧ z.H.coeff 3=0 ∧ z.H.coeff 2=1/3 ∧ z.H.coeff 1=z.W.coeff 1/3 ∧ z.H.coeff 0=z.W.coeff 0/3 := by
  rw [z.toFront.odd4,z.toFront.odd3,z.toFront.odd2,z.toFront.odd1,z.direction0,
    z.n_slot,z.m_slot,z.toFront.second_odd,z.toFront.third_odd,z.toFront.first_odd,b,g]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> ring

theorem lower_rows (b : z.d.coeff 2=0) (g : z.h.coeff 2=1) :
    z.L.coeff 3=0 ∧ z.L.coeff 2=0 ∧ z.L.coeff 1=0 ∧ z.M.coeff 2=0 ∧ z.M.coeff 1=0 ∧ z.M.coeff 0= -z.P.coeff 4/3 := by
  obtain ⟨dd,r,_,_,_,a4,a3,a2,a1,a0⟩ := z.low_direction b g
  have t2 : z.M.coeff 2=0 := by
    have e := z.balance8
    rw [a4,zero_mul,zero_add] at e
    exact e.symm
  have t1 : z.M.coeff 1=0 := by
    have e := z.balance7
    rw [a4,a3,t2] at e
    linear_combination -e
  have t0 : z.M.coeff 0= -z.P.coeff 4/3 := by
    have e := z.balance6
    rw [a4,a3,a2,t2,t1] at e
    linear_combination -e
  have f : z.L.coeff 3=0 := by
    have e := z.jet3
    rw [z.toFront.even3,b,dd,r,a3,a2,a1,a0] at e
    linear_combination -3*e/2
  have I : z.L.coeff 2=0 := by
    have e := z.jet2
    rw [z.t2,dd,r,a2,a1,a0,t2,z.projOdd,coeff_add,coeff_C_mul,b,coeff_C,ite_eq_right (by decide)] at e
    linear_combination -3*e/2
  have j : z.L.coeff 1=0 := by
    have e := z.jet1
    rw [z.t1,r,a1,a0,t1,z.projOdd,coeff_add,coeff_C_mul,dd,coeff_C,ite_eq_right (by decide)] at e
    linear_combination -3*e/2
  exact ⟨f,I,j,t2,t1,t0⟩

#print axioms low_direction
#print axioms lower_rows
end Axis
end Tangent
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
