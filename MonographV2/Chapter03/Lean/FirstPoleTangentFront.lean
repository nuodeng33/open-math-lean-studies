import FirstPoleMidPivots

/-! High coefficients in the squared variable. The entire low
remainder times the odd variation has degree at most nine. After
division by the degree-six factor the four high equations remain. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

variable {E : Type} [Field E]

namespace PairRows

theorem slot6 (a b : E[X]) :
    (a*b).coeff 6=a.coeff 0*b.coeff 6+a.coeff 1*b.coeff 5+a.coeff 2*b.coeff 4+a.coeff 3*b.coeff 3+a.coeff 4*b.coeff 2+a.coeff 5*b.coeff 1+a.coeff 6*b.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ]

theorem slot7 (a b : E[X]) :
    (a*b).coeff 7=a.coeff 0*b.coeff 7+a.coeff 1*b.coeff 6+a.coeff 2*b.coeff 5+a.coeff 3*b.coeff 4+a.coeff 4*b.coeff 3+a.coeff 5*b.coeff 2+a.coeff 6*b.coeff 1+a.coeff 7*b.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ]

theorem slot8 (a b : E[X]) :
    (a*b).coeff 8=a.coeff 0*b.coeff 8+a.coeff 1*b.coeff 7+a.coeff 2*b.coeff 6+a.coeff 3*b.coeff 5+a.coeff 4*b.coeff 4+a.coeff 5*b.coeff 3+a.coeff 6*b.coeff 2+a.coeff 7*b.coeff 1+a.coeff 8*b.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ]

end PairRows
namespace Tangent

theorem front_cut {T H V d P J B : E[X]}
    (t : T.Monic) (nt : T.natDegree=6)
    (nh : H.natDegree≤4) (np : P.natDegree≤5) (nb : B.natDegree≤5)
    (eq : 0=B+H*P+T*J+2*T*H*V+T*T*d) :
    (T*d+2*(H*V)+J).natDegree≤3 := by
  let M := T*d+2*(H*V)+J
  have e : T*M= -(B+H*P) := by
    unfold M
    linear_combination -eq
  by_cases z : M=0
  · change M.natDegree≤3
    rw [z,natDegree_zero]
    decide
  have b : (T*M).natDegree≤9 := by
    rw [e,natDegree_neg]
    exact bound_add_same (nb.trans (by decide)) (natDegree_mul_le.trans (by omega))
  rw [natDegree_mul t.ne_zero z,nt] at b
  change M.natDegree≤3
  omega

structure Front (E : Type) [Field E] where
  T : E[X]
  H : E[X]
  V : E[X]
  W : E[X]
  L : E[X]
  d : E[X]
  k : E[X]
  h : E[X]
  J : E[X]
  mt : T.Monic
  dt : T.natDegree=6
  mv : V.Monic
  dv : V.natDegree=4
  mw : W.Monic
  dw : W.natDegree=2
  dl : L.natDegree≤3
  da : H.natDegree≤4
  dd : d.natDegree≤2
  dk : k.natDegree≤0
  dh : h.natDegree≤2
  dj : J.natDegree≤5
  tot : T=L+V*W
  der : H=h+d*W+V*k
  high : (T*d+2*(H*V)+J).natDegree≤3

namespace Front
variable (z : Front E)

theorem t6 : z.T.coeff 6=1 := z.dt ▸ z.mt.coeff_natDegree
theorem v4 : z.V.coeff 4=1 := z.dv ▸ z.mv.coeff_natDegree
theorem w2 : z.W.coeff 2=1 := z.dw ▸ z.mw.coeff_natDegree

#print axioms t6
#print axioms front_cut
end Front
end Tangent
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
