import FirstPoleAxisFixed
import FirstPoleAxisMid

/-! The early odd layer with vanishing seventh and eleventh entries. No projected proportionality of the two lower quotients is required. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]


open MultiplicationBudget.BReflection.QuarterRank Tangent
variable {E : Type} [Field E]

structure EarlySection (E : Type) [Field E] extends Front E where
  P : E[X]
  R : E[X]
  B : E[X]
  nt0 : T.coeff 0=0
  nt2 : T.coeff 2=0
  dr : R.natDegree≤5
  db : B.natDegree≤5
  smallP : P.natDegree≤4
  smallJ : J.natDegree≤2
  relation : 0=B+H*P+T*J+2*T*H*V+T*T*d

namespace EarlySection
variable (z : EarlySection E)

def M := z.T*z.d+2*(z.H*z.V)+z.J

theorem identity : 0=z.B+z.H*z.P+z.T*z.M := by
  unfold M
  linear_combination z.relation

theorem smallM : z.M.natDegree≤2 := by
  have t : z.T*z.M= -(z.B+z.H*z.P) := eq_neg_of_add_eq_zero_right z.identity.symm
  by_cases a : z.M=0
  · rw [a,natDegree_zero]
    decide
  have u : (z.T*z.M).natDegree≤8 := by
    rw [t,natDegree_neg]
    have p := z.smallP
    have h := z.da
    exact bound_add_same (z.db.trans (by decide)) (natDegree_mul_le.trans (by omega))
  rw [natDegree_mul z.mt.ne_zero a,z.dt] at u
  omega

theorem t1 :
    z.T.coeff 1=z.L.coeff 1+z.V.coeff 0*z.W.coeff 1+z.V.coeff 1*z.W.coeff 0 := by
  have a := congrArg (fun F : E[X] => F.coeff 1) z.tot
  simp only [coeff_add,
    PairRows.slot1] at a
  linear_combination a

theorem t2 :
    z.T.coeff 2=z.L.coeff 2+z.V.coeff 0+z.V.coeff 1*z.W.coeff 1+z.V.coeff 2*z.W.coeff 0 := by
  have a := congrArg (fun F : E[X] => F.coeff 2) z.tot
  simp only [coeff_add,
    PairRows.slot2,
    z.toFront.w2] at a
  linear_combination a

theorem direction0 :
    z.H.coeff 0=z.h.coeff 0+z.d.coeff 0*z.W.coeff 0+z.V.coeff 0*z.k.coeff 0 := by
  have a := congrArg (fun F : E[X] => F.coeff 0) z.der
  simp only [coeff_add,
    mul_coeff_zero] at a
  linear_combination a

theorem jet4 :
    z.T.coeff 2*z.d.coeff 2+z.T.coeff 3*z.d.coeff 1+z.T.coeff 4*z.d.coeff 0+2*(z.H.coeff 0+z.H.coeff 1*z.V.coeff 3+z.H.coeff 2*z.V.coeff 2+z.H.coeff 3*z.V.coeff 1+z.H.coeff 4*z.V.coeff 0)=0 := by
  have a := coeff_eq_zero_above z.smallM (by decide : 2 < 4)
  unfold M at a
  simp only [coeff_add,
    PairRows.slot4,
    coeff_ofNat_mul,
    z.nt0,
    coeff_eq_zero_above z.dd (by decide : 2 < 3),
    coeff_eq_zero_above z.dd (by decide : 2 < 4),
    z.toFront.v4,
    coeff_eq_zero_above z.smallJ (by decide : 2 < 4)] at a
  linear_combination a

theorem jet3 :
    z.T.coeff 1*z.d.coeff 2+z.T.coeff 2*z.d.coeff 1+z.T.coeff 3*z.d.coeff 0+2*(z.H.coeff 0*z.V.coeff 3+z.H.coeff 1*z.V.coeff 2+z.H.coeff 2*z.V.coeff 1+z.H.coeff 3*z.V.coeff 0)=0 := by
  have a := coeff_eq_zero_above z.smallM (by decide : 2 < 3)
  unfold M at a
  simp only [coeff_add,
    PairRows.slot3,
    coeff_ofNat_mul,
    z.nt0,
    coeff_eq_zero_above z.dd (by decide : 2 < 3),
    coeff_eq_zero_above z.smallJ (by decide : 2 < 3)] at a
  linear_combination a

theorem jet2 :
    z.T.coeff 1*z.d.coeff 1+z.T.coeff 2*z.d.coeff 0+2*(z.H.coeff 0*z.V.coeff 2+z.H.coeff 1*z.V.coeff 1+z.H.coeff 2*z.V.coeff 0)+z.J.coeff 2=z.M.coeff 2 := by
  have a := (rfl : z.M.coeff 2=z.M.coeff 2)
  change (z.T*z.d+2*(z.H*z.V)+z.J).coeff 2=z.M.coeff 2 at a
  simp only [coeff_add,
    PairRows.slot2,
    coeff_ofNat_mul,
    z.nt0] at a
  linear_combination a

theorem balance8 :
    0=z.H.coeff 4*z.P.coeff 4+z.M.coeff 2 := by
  have a := congrArg (fun F : E[X] => F.coeff 8) z.identity
  simp only [coeff_add,
    PairRows.slot8,
    coeff_zero,
    coeff_eq_zero_above z.db (by decide : 5 < 8),
    coeff_eq_zero_above z.da (by decide : 4 < 5),
    coeff_eq_zero_above z.da (by decide : 4 < 6),
    coeff_eq_zero_above z.da (by decide : 4 < 7),
    coeff_eq_zero_above z.da (by decide : 4 < 8),
    coeff_eq_zero_above z.smallP (by decide : 4 < 5),
    coeff_eq_zero_above z.smallP (by decide : 4 < 6),
    coeff_eq_zero_above z.smallP (by decide : 4 < 7),
    coeff_eq_zero_above z.smallP (by decide : 4 < 8),
    z.nt0,
    z.toFront.t6,
    coeff_eq_zero_above z.dt.le (by decide : 6 < 7),
    coeff_eq_zero_above z.dt.le (by decide : 6 < 8),
    coeff_eq_zero_above z.smallM (by decide : 2 < 3),
    coeff_eq_zero_above z.smallM (by decide : 2 < 4),
    coeff_eq_zero_above z.smallM (by decide : 2 < 5),
    coeff_eq_zero_above z.smallM (by decide : 2 < 6),
    coeff_eq_zero_above z.smallM (by decide : 2 < 7),
    coeff_eq_zero_above z.smallM (by decide : 2 < 8)] at a
  linear_combination a


variable [CharZero E]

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


theorem axis_intercept (b : z.d.coeff 2≠0) (f : z.L.coeff 3=0)
    (j : z.h.coeff 1=z.W.coeff 1*z.h.coeff 2) : z.toFront.G₀=0 := by
  have e := z.n_slot
  rw [f,j] at e
  apply (mul_eq_zero.mp (show z.d.coeff 2*z.toFront.G₀=0 by
    linear_combination 2*e/3)).resolve_left b

theorem low_even (b : z.d.coeff 2≠0) (f : z.L.coeff 3=0) :
    z.L.coeff 1=z.L.coeff 2*z.W.coeff 1 := by
  have a := z.jet3
  rw [z.t1,z.t2,z.toFront.even3,z.direction0,z.toFront.odd1,
    z.toFront.odd2,z.toFront.odd3,z.n_slot,z.m_slot,z.toFront.third_odd,
    z.toFront.second_odd,z.toFront.first_odd,f] at a
  unfold Front.G₀ Front.intercept at a
  apply mul_left_cancel₀ b
  linear_combination a

#print axioms balance8
#print axioms axis_intercept
#print axioms low_even
end EarlySection
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
