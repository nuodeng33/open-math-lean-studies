import FirstPoleAxisRegular

/-! The two bottom odd coefficients and the third even one force the intercept to vanish. The argument includes zero slope. -/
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

open PairRows
variable {z} {y : Frame E} {x : E}

namespace Aligned
variable (a : Aligned z y x)

include a in
theorem intercept_zero (d : z.d.coeff 2=0) (g : z.h.coeff 2=1) : z.toFront.G₀=0 := by
  obtain ⟨b,r,t,q,h,j⟩ := a.leading
  obtain ⟨dd,ct,k,n,m,_⟩ := z.low_direction d g
  obtain ⟨l,i,o,_⟩ := z.lower_rows d g
  have ff : y.f.coeff 0=0 := by rw [a.slope',d,k,sub_zero]
  have e0 : y.h.coeff 0=z.W.coeff 0+2*x/3 := by
    rw [a.lower',a.octic']
    simp only [coeff_sub,coeff_C_zero,coeff_add,mul_coeff_zero,ff,m,k,ct]
    ring
  have b' : y.b.coeff 2=z.V.coeff 2-x := by rw [a.octic,coeff_sub,coeff_C_mul,y.g2,mul_one]
  have b'' : y.b.coeff 1=z.V.coeff 1-x*(z.V.coeff 3-z.W.coeff 1) := by rw [a.octic,coeff_sub,coeff_C_mul,a.slope]
  have q' : y.q.coeff 2= -x*(z.V.coeff 2-x-(z.W.coeff 0+z.W.coeff 1*(z.V.coeff 3-z.W.coeff 1)+y.g.coeff 0)) := by
    rw [a.lower,coeff_sub,coeff_C_mul,coeff_sub,b',PairRows.slot2,z.toFront.w2,y.g2,a.slope,i]
    ring
  have q'' : y.q.coeff 1= -x*(z.V.coeff 1-x*(z.V.coeff 3-z.W.coeff 1)-(z.W.coeff 0*(z.V.coeff 3-z.W.coeff 1)+z.W.coeff 1*y.g.coeff 0)) := by
    rw [a.lower,coeff_sub,coeff_C_mul,coeff_sub,b'',PairRows.slot1,a.slope,o]
    ring
  have u : y.u.coeff 0=y.q.coeff 2 := by
    have e := y.u_zero
    rw [←y.u_one,q,l,zero_mul,add_zero,mul_zero,zero_add] at e
    exact e.symm
  have ev := y.next_even
  rw [←y.u_one,q,l,u,a.slope,b,q',q''] at ev
  have p : x*(z.toFront.G₀+x*(z.V.coeff 3-2*z.W.coeff 1))=0 := by
    unfold Front.G₀ Front.intercept
    linear_combination ev
  have s := y.last_one
  have w := y.last_two
  rw [←y.u_one,q,l,←y.v_zero,h,g,t,dd,ff,e0,j,n,a.slope,b''] at s
  rw [←y.u_one,q,l,←y.v_zero,h,g,t,dd,r,d,ff,e0,j,n,a.slope,b'] at w
  have c : z.toFront.G₀+5*x*(z.V.coeff 3-2*z.W.coeff 1)/3=0 := by
    unfold Front.G₀ Front.intercept
    linear_combination s-z.W.coeff 1*w
  rcases mul_eq_zero.mp p with e|e
  · rw [e] at c
    linear_combination c
  linear_combination 5*e/2-3*c/2

include a in
theorem force : z.Dominant :=
  Or.inr ⟨a.theta,a.next,fun d g => Or.inr (a.intercept_zero d g)⟩

#print axioms intercept_zero
#print axioms force
end Aligned
end Axis
end Tangent
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
