import FirstPoleOrdinaryChoose
import FirstPoleFixedNorm

/-! The common list consists of three coefficients of the octic,
two of the quartic, one scalar depending on the case and the
normalized constant of the odd remainder. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2150000
set_option maxRecDepth 20000

open MultiplicationBudget.BReflection.QuarterRank
variable {E : Type} [Field E] [CharZero E]

namespace Tangent.Front
variable (z : Front E)

theorem scalar_choice (r : z.Restricted) (nd : 0<z.H.natDegree) :
    ∃ u a : E, u≠0 ∧ ∀ D : IntermediateField ℚ E,
      z.V.coeff 1∈D → z.V.coeff 2∈D → z.W.coeff 0∈D → z.W.coeff 1∈D → a∈D →
      z.V.coeff 3∈D ∧ z.L.coeff 3∈D ∧ u*z.d.coeff 2∈D ∧
      u*z.h.coeff 2∈D ∧ u*z.h.coeff 1∈D := by
  have two (D : IntermediateField ℚ E) : (2:E)∈D := by
    rw [show (2:E)=1+1 by ring]
    exact D.add_mem D.one_mem D.one_mem
  rcases z.choices r nd with ⟨b,f,g,n⟩|⟨v,n,⟨b,f⟩|⟨b,h⟩⟩
  · refine ⟨(z.d.coeff 2)⁻¹,z.V.coeff 3,inv_ne_zero b,?_⟩
    intro D v1 v2 m k a
    have w : z.G₀∈D := by
      unfold G₀ intercept
      exact D.add_mem (D.sub_mem (D.sub_mem (D.add_mem
        (D.sub_mem (D.mul_mem a m) (D.mul_mem a (by rw [pow_two];exact D.mul_mem k k)))
        (D.mul_mem v2 k)) v1) (D.mul_mem (D.mul_mem (two D) m) k)) (by rw [pow_succ,pow_two];exact D.mul_mem (D.mul_mem k k) k)
    rw [n,f,g,mul_zero,←mul_assoc _ (-z.d.coeff 2),mul_neg,inv_mul_cancel₀ b,neg_mul,one_mul]
    exact ⟨a,D.zero_mem,D.one_mem,D.zero_mem,D.neg_mem w⟩
  · refine ⟨(z.d.coeff 2)⁻¹,(z.d.coeff 2)⁻¹*z.h.coeff 2,inv_ne_zero b,?_⟩
    intro D _ _ _ k a
    rw [v,f,n,inv_mul_cancel₀ b,mul_left_comm _ (z.W.coeff 1)]
    exact ⟨D.mul_mem (two D) k,D.zero_mem,D.one_mem,a,D.mul_mem k a⟩
  refine ⟨(z.h.coeff 2)⁻¹,z.L.coeff 3,inv_ne_zero h,?_⟩
  intro D _ _ _ k a
  rw [v,b,n,mul_zero,inv_mul_cancel₀ h,mul_left_comm _ (z.W.coeff 1),
    inv_mul_cancel₀ h,mul_one]
  exact ⟨D.mul_mem (two D) k,a,D.zero_mem,D.one_mem,k⟩

theorem seven_inputs (r : z.Restricted) (nd : 0<z.H.natDegree) :
    ∃ u a : E, u≠0 ∧ ∀ D : IntermediateField ℚ E,
      z.V.coeff 0∈D → z.V.coeff 1∈D → z.V.coeff 2∈D →
      z.W.coeff 0∈D → z.W.coeff 1∈D → a∈D → u*z.h.coeff 0∈D →
      (∀ i, 3 ≤ i → z.T.coeff i∈D) ∧ written D z.V ∧ written D (C u*z.H) ∧
       written D (C u*z.d) := by
  obtain ⟨u,a,nu,sel⟩ := z.scalar_choice r nd
  refine ⟨u,a,nu,?_⟩
  intro D v0 v1 v2 w0 w1 s m
  obtain ⟨v3,f,b,g,n⟩ := sel D v1 v2 w0 w1 s
  have v : written D z.V := by
    apply written.leading z.mv z.dv
    intro i hi
    interval_cases i
    · exact v0
    · exact v1
    · exact v2
    exact v3
  have w : written D z.W := by
    apply written.leading z.mw z.dw
    intro i hi
    interval_cases i
    · exact w0
    exact w1
  exact ⟨z.upper_entries v w f,v,z.slopes v w b g n m⟩

#print axioms scalar_choice
#print axioms seven_inputs
end Tangent.Front
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
