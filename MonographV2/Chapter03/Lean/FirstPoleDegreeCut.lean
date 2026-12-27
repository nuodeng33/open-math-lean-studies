import FirstPoleEvenLabels

/-! A constant odd variation of a degree-six even part forces the
even part of the quotient remainder to be constant. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000

variable {E : Type} [Field E]

theorem degree_six_divisor {T U : E[X]} (ht : T.natDegree=6)
    (hu : U.natDegree≤5) (hd : T ∣ U) : U=0 := by
  by_contra ne
  have h := (natDegree_le_of_dvd hd ne).trans hu
  omega

theorem constant_variation {T V P D W B C₁ : E[X]} {o c : E}
    (ht : T.natDegree=6) (hv : V.natDegree=4) (hp : P.natDegree≤5)
    (hw : W.natDegree≤2) (hb : B.natDegree≤5)
    (dn : D≠0) (deg : D.natDegree=0)
    (hr : C₁=C o*W+C c)
    (eq : 0=C₁+D*P+T*B+2*T*D*V+T*T*W) :
    W=0 ∧ P.natDegree=0 := by
  have cap : C₁.natDegree≤5 := by
    rw [hr]
    exact bound_add_same ((natDegree_C_mul_le ..).trans (hw.trans (by decide)))
      (by rw [natDegree_C];decide)
  have dp : (D*P).natDegree≤5 :=
    (natDegree_mul_le ..).trans (by omega)
  have hh : C₁+D*P=0 := by
    apply degree_six_divisor ht (bound_add_same cap dp)
    exact ⟨-(B+2*D*V+T*W),by linear_combination -eq⟩
  have nt : T≠0 := by
    intro h
    rw [h,natDegree_zero] at ht
    contradiction
  have e : B+2*D*V+T*W=0 := by
    apply (mul_eq_zero.mp (show T*(B+2*D*V+T*W)=0 by
      linear_combination -eq-hh)).resolve_left nt
  have h2 : (2*D*V).natDegree≤5 := by
    have k : (2:E[X]).natDegree=0 := by
      rw [←map_ofNat (C : E →+* E[X]) 2,natDegree_C]
    have f : ((2:E[X])*D).natDegree ≤ (2:E[X]).natDegree+D.natDegree := natDegree_mul_le
    exact (natDegree_mul_le ..).trans (by omega)
  have b : B+2*D*V=0 := by
    apply degree_six_divisor ht (bound_add_same hb h2)
    exact ⟨-W,by linear_combination e⟩
  rw [b,zero_add] at e
  have nz := (mul_eq_zero.mp e).resolve_left nt
  refine ⟨nz,?_⟩
  rw [hr,nz,mul_zero,zero_add] at hh
  have h : D*P= -C c := eq_neg_of_add_eq_zero_right hh
  by_cases p : P=0
  · rw [p,natDegree_zero]
  have d := congrArg natDegree h
  rw [natDegree_mul dn p,natDegree_neg,natDegree_C,deg,zero_add] at d
  exact d

#print axioms degree_six_divisor
#print axioms constant_variation
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
