module
public import RollingFourier.BlockStep
public import RollingFourier.PreparationTrace
@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset
noncomputable section

theorem lawSupport_combine (p q:Law) : lawSupport (p.combine q)=
  ((lawSupport p) ×ˢ (lawSupport q)).image (fun ab=>ab.1+ab.2) := by
  classical
  ext z
  simp only [lawSupport,mem_image,mem_univ,true_and,mem_product]
  constructor
  · rintro ⟨ab,rfl⟩
    exact ⟨(p.x ab.1,q.x ab.2),⟨⟨ab.1,rfl⟩,⟨ab.2,rfl⟩⟩,rfl⟩
  · rintro ⟨⟨a,b⟩,⟨⟨i,rfl⟩,⟨j,rfl⟩⟩,rfl⟩
    exact ⟨(i,j),rfl⟩

theorem pairMergeSupport_card_le_physical (p q ζ:Law) :
    (pairMergeSupport p q ζ).card≤
      ((lawSupport p).card*(lawSupport q).card)^2+
      (lawSupport p).card*(lawSupport q).card*(lawSupport ζ).card := by
  have hspq : (lawSupport (p.combine q)).card ≤ (lawSupport p).card*(lawSupport q).card := by
    rw [lawSupport_combine]
    exact card_image_le.trans (le_of_eq (card_product _ _))
  unfold pairMergeSupport
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine card_image_le.trans ?_
    rw [card_product,sq]
    exact Nat.mul_le_mul hspq hspq
  · refine card_image_le.trans ?_
    rw [card_product]
    exact Nat.mul_le_mul_right _ hspq

theorem originalMixtures_support (G:ℕ→Finset ℕ) (p:ℕ)
    (hp:0<(G p).card) (h1:0<(G 1).card) :
    lawSupport (originalMixtures G p)=((G p) ∪ G 1).image (fun z:ℕ=>(z:ℤ)) := by
  classical
  unfold originalMixtures sourceLawOrOne
  rw [dite_eq_left hp,dite_eq_left h1]
  ext z
  simp only [lawSupport,mem_image,mem_univ,true_and,mem_union]
  constructor
  · rintro ⟨a,rfl⟩
    cases a with
    | inl i => exact ⟨i.val,Or.inl i.property,rfl⟩
    | inr i => exact ⟨i.val,Or.inr i.property,rfl⟩
  · rintro ⟨i,h,rfl⟩
    rcases h with h|h
    · exact ⟨Sum.inl ⟨i,h⟩,rfl⟩
    · exact ⟨Sum.inr ⟨i,h⟩,rfl⟩

theorem originalMixtures_support_le (G:ℕ→Finset ℕ) (p n:ℕ)
    (hp:0<(G p).card) (h1:0<(G 1).card) (hc:((G p)∪G 1).card≤n) :
    (lawSupport (originalMixtures G p)).card≤n := by
  rw [originalMixtures_support G p hp h1]
  exact card_image_le.trans hc

#print axioms pairMergeSupport_card_le_physical
#print axioms originalMixtures_support
end
end MultiplicationBudget.RollingFourier
