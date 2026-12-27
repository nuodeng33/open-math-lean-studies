import FirstPoleWideGrade

/-! An exact calculation of three upper slots of the two rescaled columns. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

theorem linear_at (T V W L P : K[X]) (z d b h : K) (i : ℕ) (hi : 5 ≤ i) :
    (linear T V W L P z d b h).coeff i=
      2*(d*V.coeff (i-2)+b*V.coeff (i-3)+h*d*V.coeff i+h*b*V.coeff (i-1))-
      z*(P.coeff (i-2)+h*P.coeff i)-2*(L.coeff (i-2)+h*L.coeff i)+
      (z*T.coeff (i-1)+W.coeff (i-1))*P.coeff 11+
      (if i=5 then P.coeff 11 else 0) := by
  let H := axis h
  let B := offset d b
  let J := twist V P b
  have ha : 2*H*B*V=C 2*(C d*(X^2*V)+C b*(X^3*V)+C (h*d)*V+C (h*b)*(X^1*V)) := by
    unfold H B axis offset
    simp only [map_ofNat,map_mul]
    ring
  have hg (Q : K[X]) : (H*Q).coeff i=Q.coeff (i-2)+h*Q.coeff i := by
    rw [show H=X^2+C h by rfl,add_mul,coeff_add,coeff_X_pow_mul',
      ite_eq_left (by omega),coeff_C_mul]
  have hd : B.natDegree≤1 := by unfold B offset;compute_degree!
  have he : ((C z*T+(W+B))*(C (P.coeff 11)*X)).coeff i=
      (z*T.coeff (i-1)+W.coeff (i-1))*P.coeff 11 := by
    rw [show (C z*T+(W+B))*(C (P.coeff 11)*X)=C (P.coeff 11)*(X^1*(C z*T+(W+B))) by ring,
      coeff_C_mul,coeff_X_pow_mul',ite_eq_left (by omega),coeff_add,coeff_C_mul,coeff_add,
      coeff_eq_zero_above hd (by omega),add_zero,mul_comm]
  have hj : (H*J).coeff i= -(if i=5 then P.coeff 11 else 0) := by
    have h3 : J.natDegree≤3 := by unfold J twist;compute_degree!
    rw [hg,coeff_eq_zero_above h3 (by omega : 3 < i),mul_zero,add_zero]
    by_cases k : i=5
    · subst i
      rw [ite_eq_left rfl]
      change J.coeff 3=_
      unfold J twist
      rw [coeff_add,coeff_C_mul,coeff_X_pow_self,mul_one,coeff_C,ite_eq_right (by decide),add_zero]
    rw [coeff_eq_zero_above h3 (by omega),ite_eq_right k,neg_zero]
  change (2*H*B*V-C z*(H*P)-2*H*L+(C z*T+(W+B))*(C (P.coeff 11)*X)-H*J).coeff i=_
  rw [ha,show 2*H*L=C 2*(H*L) by rw [map_ofNat,mul_assoc],
    coeff_sub,coeff_add,coeff_sub,coeff_sub,coeff_C_mul,coeff_add,coeff_add,coeff_add,
    coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_C_mul,
    coeff_X_pow_mul',ite_eq_left (by omega),coeff_X_pow_mul',ite_eq_left (by omega),
    coeff_X_pow_mul',ite_eq_left (by omega),coeff_C_mul,hg,coeff_C_mul,hg,he,hj]
  ring

#print axioms linear_at
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
