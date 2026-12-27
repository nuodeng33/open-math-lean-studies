import FirstPeakOcticMiddleLow
import FirstPeakOcticMiddleTraceP

/-! Specialization of the exact P-column Bezout trace to the original triangular equations. Neither the scaled H nor the half-difference is inverted. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]
namespace Middle
namespace ColumnP

/-- Exact low-row substitutions with the common denominator retained. -/
theorem coefficients {p a b f s r n e : K}
    (low : Low p 1 1 0 a b f s r n e) :
    D p 1*f=vN p ∧ D p 1*e=vE p ∧ D p 1*H a b n=vH p ∧
    D p 1*T b 1 0=vT p ∧
    -8*D p 1*(a-f*b)=vA p ∧
    -D p 1*(20*b^2*1+0/3)=vB p ∧
    -D p 1*(s-f*r)=vC p ∧ D p 1*1/3=vL p := by
  obtain ⟨hr,hb,hs,ha,he,hn,hf⟩ := reduce low
  have k : D p 1*f=vN p := by
    rw [hf]
    unfold M E A T S B vN
    ring
  refine ⟨k,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [he]
    have δ := congrArg (fun x => x*E p 1 1 0 0) k
    unfold E A T S B D vN at δ
    unfold E A T S B D vE
    linear_combination δ
  · rw [ha,hb,hn]
    have δ := congrArg (fun x => x*H (A p 1 1 0) (B p 1) (N p 1 1 0 0)) k
    unfold H N E A T S B D vN at δ
    unfold H N E A T S B D vH
    linear_combination δ
  · rw [hb]
    unfold B T D vT
    ring
  · rw [ha,hb]
    unfold D A S B vA
    ring
  · rw [hb]
    unfold D B vB
    ring
  · rw [hr,hs]
    unfold S D vC
    ring
  · unfold D vL
    ring

theorem project {p a b f s r n e : K}
    (low : Low p 1 1 0 a b f s r n e) (high : High 1 1 0 a b f s r n e) :
    False := by
  obtain ⟨fn,en,hn,tn,c3,c2,c1,c0⟩ := coefficients low
  obtain ⟨firstEq,secondEq⟩ := high
  rcases secondEq rfl with ⟨zh,ze⟩|me
  · exfalso
    apply poles p
    · rw [←hn,zh,mul_zero]
    rw [←en,←tn,ze]
    ring
  have z1 : vF p=0 := by
    rw [first,←en,←tn,←fn,←hn]
    linear_combination (D p 1)^2*firstEq
  have z2 : vG p=0 := by
    rw [second,←en,←hn,←c3,←c2,←c1,←c0]
    unfold Minor at me
    linear_combination (D p 1)^4*me
  have c := identity p
  rw [z1,z2,mul_zero,mul_zero,zero_add] at c
  exact one_ne_zero c.symm

#print axioms coefficients
#print axioms project
end ColumnP
end Middle
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
