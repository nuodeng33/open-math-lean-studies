import SecondOriginalGap

namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
variable {R : Type} [CommRing R]

lemma cubic_expansion (P : R[X]) (h : P.natDegree ≤ 3) :
    P = C (P.coeff 3)*X^3+C (P.coeff 2)*X^2+C (P.coeff 1)*X+C (P.coeff 0) := by
  ext i
  by_cases hi : i ≤ 3
  · interval_cases i <;> simp [coeff_C_mul,coeff_X_pow]
  · simp [coeff_eq_zero_above h (by omega : 3 < i),coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,
      show i ≠ 3 by omega,show i ≠ 2 by omega,show i ≠ 1 by omega,show i ≠ 0 by omega]

theorem gap_quartic_slots {P U : R[X]} (hp : P.natDegree ≤ 6) (hu : Centered U 4) :
    (P*U).coeff 10=P.coeff 6 ∧ (P*U).coeff 9=P.coeff 5 ∧
      (P*U).coeff 7=P.coeff 3+U.coeff 2*P.coeff 5+U.coeff 1*P.coeff 6 := by
  have he (i : ℕ) (hi : 4 < i) : (P*U).coeff i=
      P.coeff (i-4)+P.coeff (i-2)*U.coeff 2+P.coeff (i-1)*U.coeff 1+P.coeff i*U.coeff 0 := by
    conv_lhs => rw [w_expand hu]
    simp only [mul_add,←mul_assoc,coeff_add,coeff_mul_X_pow',ite_eq_left (by omega : 4 ≤ i),
      ite_eq_left (by omega : 2 ≤ i),coeff_mul_C]
    have h1 : ((P*C (U.coeff 1))*X).coeff i=P.coeff (i-1)*U.coeff 1 := by
      rw [←pow_one (X:R[X]),coeff_mul_X_pow',ite_eq_left (by omega),coeff_mul_C]
    rw [h1]
  rw [he 10 (by decide),he 9 (by decide),he 7 (by decide)]
  have e7 := coeff_eq_zero_above hp (by decide : 6 < 7)
  have e8 := coeff_eq_zero_above hp (by decide : 6 < 8)
  have e9 := coeff_eq_zero_above hp (by decide : 6 < 9)
  have e10 := coeff_eq_zero_above hp (by decide : 6 < 10)
  norm_num [e7,e8,e9,e10]
  ring

variable [Nontrivial R]

/-- An eleven-degree numerator needs only the three highest
quotient slots in order to read the degree-seven remainder. -/
theorem octic_slot7 {A Q : R[X]} (ha : A.natDegree ≤ 11) (hq : Centered Q 8) :
    (A%ₘQ).coeff 7=A.coeff 7-Q.coeff 6*A.coeff 9-Q.coeff 5*A.coeff 10-
      (Q.coeff 4-Q.coeff 6^2)*A.coeff 11 := by
  let D := A/ₘQ
  let P := A%ₘQ
  have dD : D.natDegree ≤ 3 := by
    unfold D
    rw [natDegree_divByMonic _ hq.monic,hq.degree]
    omega
  have dP : P.natDegree ≤ 7 := Nat.le_of_lt_succ (rem_bound hq.monic hq.degree (by decide))
  have eh : P+Q*D=A := modByMonic_add_div _ _
  have e (i : ℕ) (hi : 3 ≤ i) :
      P.coeff i + (Q.coeff (i-3)*D.coeff 3 + Q.coeff (i-2)*D.coeff 2 +
        Q.coeff (i-1)*D.coeff 1 + Q.coeff i*D.coeff 0) = A.coeff i := by
    have t := congrArg (fun p : R[X] => p.coeff i) eh
    change (P+Q*D).coeff i=A.coeff i at t
    rw [coeff_add,cubic_expansion D dD] at t
    have e₁ : ((Q*C (D.coeff 1))*X).coeff i = Q.coeff (i-1)*D.coeff 1 := by
      rw [←pow_one (X:R[X]),coeff_mul_X_pow',ite_eq_left (by omega),coeff_mul_C]
    simpa only [mul_add,←mul_assoc,coeff_add,coeff_mul_X_pow',ite_eq_left hi,
      ite_eq_left (by omega : 2 ≤ i),coeff_mul_C,e₁] using t
  have e11 := e 11 (by decide)
  have e10 := e 10 (by decide)
  have e9 := e 9 (by decide)
  have e7 := e 7 (by decide)
  have q7 : Q.coeff 7 = 0 := hq.prev (by decide)
  have q9 := coeff_eq_zero_above hq.degree.le (by decide : 8 < 9)
  have q10 := coeff_eq_zero_above hq.degree.le (by decide : 8 < 10)
  have q11 := coeff_eq_zero_above hq.degree.le (by decide : 8 < 11)
  have p9 := coeff_eq_zero_above dP (by decide : 7 < 9)
  have p10 := coeff_eq_zero_above dP (by decide : 7 < 10)
  have p11 := coeff_eq_zero_above dP (by decide : 7 < 11)
  norm_num [p9,p10,p11,q7,hq.top,q9,q10,q11] at e7 e9 e10 e11
  change P.coeff 7=_
  linear_combination e7-Q.coeff 6*e9-Q.coeff 5*e10-(Q.coeff 4-Q.coeff 6^2)*e11

#print axioms gap_quartic_slots
#print axioms octic_slot7
end
end MultiplicationBudget.BRowBridge
