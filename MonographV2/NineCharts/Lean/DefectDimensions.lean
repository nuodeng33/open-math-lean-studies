import NormalOperators
import JointIncidenceDimension

/-! All three estimates on arbitrary characteristic-zero extension points.
The first and second bad loci are defined by actual normal rank below ten. -/
namespace MultiplicationBudget.BReflection.SourceDimension
open Set QuarterRank
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
variable {E : Type} [Field E] [CharZero E]

theorem first_defect_dimension (x : Fin 21 → E)
    (h : Module.finrank E (LinearMap.range (normal₁ x)) < 10) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (range x)) ≤ 15 := by
  obtain ⟨v,hv,j,hj⟩ := defect_vector _ h
  let z := assemble route₁ x v
  have even : ∀ k : Fin 21, ∃ i, ¬ FirstRank.OddSlot i ∧ route₁ i = Sum.inl k := by
    decide +kernel
  have odd : ∀ k : Fin 10, ∃ i, FirstRank.OddSlot i ∧ route₁ i = Sum.inr k := by
    decide +kernel
  have hs : range x ⊆ firstFixed z := by
    rintro _ ⟨k,rfl⟩
    obtain ⟨i,hi,r⟩ := even k
    exact ⟨i,hi,by simp [z,assemble,r]⟩
  obtain ⟨i,hi,r⟩ := odd j
  have he : z i = v j := by simp [z,assemble,r]
  have hr := first_projected_bound z
    (fun k => (first_normal_apply x v k).symm.trans (congrFun hv k))
    ⟨i,hi,by rw [he]; exact hj⟩
  apply field_degree_of_rank (n:=15)
  exact ((AlgebraicIndependent.matroid ℚ E).eRk_mono hs).trans hr

theorem second_defect_dimension (x : Fin 21 → E)
    (h : Module.finrank E (LinearMap.range (normal₂ x)) < 10) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (range x)) ≤ 15 := by
  obtain ⟨v,hv,j,hj⟩ := defect_vector _ h
  let z := assemble route₂ x v
  have even : ∀ k : Fin 21, ∃ i : Fin 31, i.val < 21 ∧ route₂ i = Sum.inl k := by
    decide +kernel
  have odd : ∀ k : Fin 10, ∃ i : Fin 31, 21 ≤ i.val ∧ route₂ i = Sum.inr k := by
    decide +kernel
  have hs : range x ⊆ firstSlots 21 z := by
    rintro _ ⟨k,rfl⟩
    obtain ⟨i,hi,r⟩ := even k
    exact ⟨i,hi,by simp [z,assemble,r]⟩
  obtain ⟨i,hi,r⟩ := odd j
  have he : z i = v j := by simp [z,assemble,r]
  have hr := second_source_bound z
    (fun k => (second_normal_apply x v k).symm.trans (congrFun hv k))
    ⟨i,hi,by rw [he]; exact hj⟩
  apply field_degree_of_rank (n:=15)
  exact ((AlgebraicIndependent.matroid ℚ E).eRk_mono hs).trans hr

#print axioms first_defect_dimension
#print axioms second_defect_dimension
#print axioms joint_incidence_dimension
end
end MultiplicationBudget.BReflection.SourceDimension
