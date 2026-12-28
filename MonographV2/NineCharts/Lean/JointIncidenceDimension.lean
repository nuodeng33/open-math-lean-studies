import CoordinateField
import OriginalSourceDimensions

/-! The simultaneous estimate before and after adjoining the two free
low readouts, and for the image in the eight fixed target coordinates. -/
namespace MultiplicationBudget.BReflection.SourceDimension
open Set StagesB QuarterRank Semilinear.SecondPole
noncomputable section

variable {E : Type} [Field E] [CharZero E]

theorem joint_image_rank (z : Source E) :
    trRank (range (H z ∘ baseIndex)) ≤ trRank (firstSlots 13 z) := by
  rw [←baseOut_original]
  apply rank_control
  rintro _ ⟨i,rfl⟩
  exact even_column_mem _ z (fun _ hj =>
    IntermediateField.subset_adjoin _ _ (firstSlots_mem hj)) i

/-- All non-base columns vanish, including the mixed response.
No genericity or rank-one condition on either kernel is needed. -/
theorem joint_incidence_dimension (z : Source E)
    (hz : ∀ i : Fin 31, i.val % 4 ≠ 0 → H z i = 0)
    (nz₁ : ∃ i : Fin 31, FirstRank.OddSlot i ∧ z i ≠ 0)
    (nz₂ : ∃ i : Fin 31, 21 ≤ i.val ∧ z i ≠ 0) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (firstSlots 11 z)) ≤ 5 ∧
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (firstSlots 13 z)) ≤ 7 ∧
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (range (H z ∘ baseIndex))) < 8 := by
  obtain ⟨ha,hb⟩ := joint_source_bound z hz nz₁ nz₂
  refine ⟨field_degree_of_rank (n:=5) ha,field_degree_of_rank (n:=7) hb,?_⟩
  have hc := field_degree_of_rank (n:=7) ((joint_image_rank z).trans hb)
  have h₈ := (Cardinal.lt_natCast_add_one_iff (n:=7)).mpr hc
  rw [←Nat.cast_add_one,show (7:ℕ) + 1 = 8 from rfl,Nat.cast_ofNat] at h₈
  exact h₈

#print axioms joint_image_rank
#print axioms joint_incidence_dimension
end
end MultiplicationBudget.BReflection.SourceDimension
