import FirstPoleHiddenCoeffs

/-! At a pole of the constant the projected quotient vanishes
in both layers. This lowers the degree of the equation for the
odd part by one more degree in the squared variable. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

open MultiplicationBudget.BReflection.QuarterRank
variable {E : Type} [Field E]

namespace Tangent

structure Axis (E : Type) [Field E] extends Front E where
  P : E[X]
  R : E[X]
  B : E[X]
  j : E
  nt0 : T.coeff 0=0
  nh : H≠0
  dr : R.natDegree≤5
  db : B.natDegree≤5
  proj : ∀ i, 2 < i → P.coeff i=P.coeff 4*V.coeff i
  projOdd : J=C (P.coeff 4)*d+C j
  relation : 0=B+H*P+T*J+2*T*H*V+T*T*d

namespace Axis
variable (z : Axis E)

def M := z.T*z.d+2*(z.H*z.V)+z.J

theorem smallP : z.P.natDegree≤4 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [z.proj i (by omega),coeff_eq_zero_above z.dv.le hi,mul_zero]

theorem smallJ : z.J.natDegree≤2 := by
  rw [z.projOdd]
  exact bound_add_same ((natDegree_C_mul_le ..).trans z.dd) (by rw [natDegree_C];decide)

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

theorem low_constant : z.L.coeff 0= -z.V.coeff 0*z.W.coeff 0 := by
  have t := z.nt0
  have eq : (z.V*z.W).coeff 0=z.V.coeff 0*z.W.coeff 0 := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num
  rw [z.tot,coeff_add,eq] at t
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left t

#print axioms smallP
#print axioms smallM
#print axioms low_constant
end Axis
end Tangent
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
