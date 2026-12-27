import FirstPoleAxisChart

/-! Two polynomial identities recording the actual reduced rows. Their linear quotients follow from the equations themselves. -/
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

def theta :=
  z.d.coeff 1-z.V.coeff 3*z.k.coeff 0-z.d.coeff 2*z.W.coeff 1+
    2*z.W.coeff 1*z.k.coeff 0

structure Quiet where
  U : E[X]
  q : E[X]
  n : E[X]
  s : E[X]
  t : E[X]
  u : E
  du : U.natDegree≤2
  ds : s.natDegree≤2
  dt : t.natDegree≤0
  middle : U.coeff 1=U.coeff 2*(z.V.coeff 3-z.W.coeff 1)
  slope : u=U.coeff 2*(z.d.coeff 2-z.k.coeff 0)
  last : z.B.coeff 5=U.coeff 2*z.theta
  even : z.R+z.L*U=s+z.V*q
  odd : z.B+z.h*U+z.L*C u=t+z.d*q+z.V*n

namespace Quiet
variable {z}
variable (a : Quiet z)

theorem cap_right {U : E[X]} (h : (z.V*U).natDegree≤5) : U.natDegree≤1 := by
  by_cases e : U=0
  · rw [e,natDegree_zero]; decide
  rw [natDegree_mul z.mv.ne_zero e,z.dv] at h
  omega

theorem dq : a.q.natDegree≤1 := by
  have eq : z.V*a.q=z.R+z.L*a.U-a.s := by rw [a.even,add_comm,add_sub_cancel_right]
  apply cap_right (z:=z)
  rw [eq]
  exact bound_sub_same (bound_add_same z.dr
    (natDegree_mul_le.trans (add_le_add z.dl a.du))) (a.ds.trans (by decide))

theorem dn : a.n.natDegree≤1 := by
  have eq : z.V*a.n=z.B+z.h*a.U+z.L*C a.u-(a.t+z.d*a.q) := by
    rw [a.odd,add_comm,add_sub_cancel_right]
  apply cap_right (z:=z)
  rw [eq]
  have hu := a.du
  have hg := z.dh
  have hq := a.dq
  have hd := z.dd
  have l := z.dl
  exact bound_sub_same (bound_add_same (bound_add_same z.db (natDegree_mul_le.trans (by omega)))
    (natDegree_mul_le.trans (by rw [natDegree_C];omega)))
    (bound_add_same (a.dt.trans (by decide)) (natDegree_mul_le.trans (by omega)))

theorem n_top : a.n.coeff 1=a.U.coeff 2*z.theta := by
  rw [←a.last]
  have eq := congrArg (fun P : E[X] => P.coeff 5) a.odd
  have g : (z.h*a.U).natDegree≤4 := natDegree_mul_le.trans (add_le_add z.dh a.du)
  have u : (z.L*C a.u).natDegree≤3 :=
    natDegree_mul_le.trans (by rw [natDegree_C,add_zero];exact z.dl)
  have d : (z.d*a.q).natDegree≤3 := natDegree_mul_le.trans (add_le_add z.dd a.dq)
  simp only [coeff_add,coeff_eq_zero_above g (by decide : 4<5),
    coeff_eq_zero_above u (by decide : 3<5),coeff_eq_zero_above d (by decide : 3<5),
    coeff_eq_zero_above a.dt (by decide : 0<5),high_coeff_mul z.dv.le a.dn,z.toFront.v4,
    add_zero,zero_add,one_mul] at eq
  exact eq.symm

#print axioms dq
#print axioms dn
#print axioms n_top
end Quiet
end Axis
end Tangent
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
