import FirstPoleAxisBOnly
import FirstPoleAxisHOnly

/-! Read the octic and quartic coefficients and the two high constraints over an intermediate field. -/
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

variable {D : IntermediateField ℚ E}

theorem num2 (D : IntermediateField ℚ E) : (2:E)∈D := by
  rw [show (2:E)=1+1 by ring]
  exact D.add_mem D.one_mem D.one_mem

theorem num3 (D : IntermediateField ℚ E) : (3:E)∈D := by
  rw [show (3:E)=2+1 by ring]
  exact D.add_mem (num2 D) D.one_mem

theorem basis_data (v0 : z.V.coeff 0∈D) (v1 : z.V.coeff 1∈D) (v2 : z.V.coeff 2∈D) (v3 : z.V.coeff 3∈D)
    (m : z.W.coeff 0∈D) (k : z.W.coeff 1∈D) (l : z.L.coeff 1∈D) (i : z.L.coeff 2∈D) (f : z.L.coeff 3∈D) :
    written D z.V ∧ written D z.W ∧ written D z.L ∧ written D z.T := by
  have v : written D z.V := by
    apply written.leading z.mv z.dv
    intro j hj
    interval_cases j
    · exact v0
    · exact v1
    · exact v2
    exact v3
  have w : written D z.W := by
    apply written.leading z.mw z.dw
    intro j hj
    interval_cases j
    · exact m
    exact k
  have a : written D z.L := by
    apply written.capped z.dl
    intro j hj
    interval_cases j
    · rw [z.low_constant]
      exact D.mul_mem (D.neg_mem v0) m
    · exact l
    · exact i
    exact f
  exact ⟨v,w,a,z.tot.symm ▸ a.add (v.mul w)⟩

theorem low_data (b : z.d.coeff 2=0) (h : z.h.coeff 2=1) (v0 : z.V.coeff 0∈D) (v1 : z.V.coeff 1∈D)
    (v2 : z.V.coeff 2∈D) (v3 : z.V.coeff 3∈D) (m : z.W.coeff 0∈D) (k : z.W.coeff 1∈D) :
    written D z.V ∧ written D z.W ∧ written D z.L ∧ written D z.T := by
  obtain ⟨f,i,l,_⟩ := z.lower_rows b h
  exact z.basis_data v0 v1 v2 v3 m k (l.symm ▸ D.zero_mem)
    (i.symm ▸ D.zero_mem) (f.symm ▸ D.zero_mem)

theorem pivot_pair (b : z.d.coeff 2= -2) :
    ∃ y : E, ∀ F : IntermediateField ℚ E,
      z.W.coeff 0∈F → z.W.coeff 1∈F → z.h.coeff 2∈F → z.V.coeff 2∈F → z.V.coeff 3∈F → z.L.coeff 2∈F →
      (z.L.coeff 3∈F → z.V.coeff 1∈F) → y∈F →
      written F z.V ∧ written F z.W ∧ written F z.L ∧ written F z.T ∧ z.P.coeff 4∈F := by
  classical
  let y := if z.L.coeff 3=0 then z.V.coeff 0 else z.L.coeff 3
  refine ⟨y,?_⟩
  intro F m k h v2 v3 i fill gen
  have f : z.L.coeff 3∈F := by
    by_cases e : z.L.coeff 3=0
    · rw [e]
      exact F.zero_mem
    simpa only [y,ite_eq_right e] using gen
  have v1 := fill f
  have r : z.r₀∈F := F.sub_mem m (F.div_mem h (num3 F))
  have u : z.u₀∈F := F.sub_mem r (by rw [pow_two];exact F.mul_mem k k)
  have v : z.v₀∈F :=
    F.sub_mem (F.sub_mem v1 (F.mul_mem v2 k)) (F.mul_mem (F.sub_mem v3 k) u)
  have a : z.V.coeff 0∈F := by
    by_cases e : z.L.coeff 3=0
    · simpa only [y,ite_eq_left e] using gen
    have t : z.V.coeff 0=z.V.coeff 3*z.v₀-z.r₀*(z.u₀-z.V.coeff 2)-z.L.coeff 2*(z.v₀+z.W.coeff 1*z.r₀)/z.L.coeff 3 := by
      field_simp
      linear_combination z.main_residual b
    rw [t]
    exact F.sub_mem (F.sub_mem (F.mul_mem v3 v) (F.mul_mem r (F.sub_mem u v2)))
      (F.div_mem (F.mul_mem i (F.add_mem v (F.mul_mem k r))) f)
  have j : z.L.coeff 1∈F := by
    rw [z.main_low b]
    exact F.add_mem (F.mul_mem f u) (F.mul_mem i k)
  obtain ⟨s,t,p,q⟩ := z.basis_data a v1 v2 v3 m k j i f
  refine ⟨s,t,p,q,?_⟩
  rw [z.main_quotient b]
  exact F.mul_mem (num2 F) (F.add_mem (F.add_mem (F.mul_mem a m)
    (F.mul_mem f v)) (F.mul_mem i r))

#print axioms basis_data
#print axioms low_data
#print axioms pivot_pair
end Axis
end Tangent
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
