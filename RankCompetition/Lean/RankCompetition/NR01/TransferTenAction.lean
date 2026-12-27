module

public import RankCompetition.NR01.TransferTenCost

/-! The birth condition, the boundary and the number of
represented labels respect every relabeling. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.CapGeometry
open RankCompetition.NR01.Odd.Slice

def rename (q : Equiv.Perm (Fin 9)) (A : NineSets) : NineSets :=
  A.image (fun X => X.image q)

lemma rename_card (q : Equiv.Perm (Fin 9)) (A : NineSets) :
    (rename q A).card = A.card :=
  card_image_of_injective _ (image_injective q.injective)

variable {A B : NineSets} {X D : Finset (Fin 9)} (q : Equiv.Perm (Fin 9))

lemma in_rename : X.image q ∈ rename q A ↔ X ∈ A := by
  rw [rename,mem_image]
  exact ⟨fun ⟨Y,hY,h⟩ => (image_injective q.injective h) ▸ hY,fun h => ⟨X,h,rfl⟩⟩

lemma rename_lower (k : ℕ) : lower (rename q A) k = rename q (lower A k) := by
  ext S
  let T := S.image q.symm
  have he : T.image q = S := by simp [T,image_image]
  rw [← he,in_rename,mem_lower,mem_lower,card_image_of_injective _ q.injective]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨Y,hY,h⟩
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hY
    exact ⟨X,hX,(image_subset_image_iff q.injective).mp h⟩
  rintro ⟨Y,hY,h⟩
  exact ⟨_,(in_rename q).mpr hY,(image_subset_image_iff q.injective).mpr h⟩

lemma rename_hits :
    hits (rename q A) (X.image q) = rename q (hits A X) := by
  ext S
  have he : (S.image q.symm).image q = S := by simp [image_image]
  rw [← he,in_rename,mem_hits,mem_hits,in_rename,image_subset_image_iff q.injective]

lemma rename_rim : rim (rename q A) = rename q (rim A) := by
  ext S
  have he : (S.image q.symm).image q = S := by simp [image_image]
  rw [← he,in_rename,mem_rim,mem_rim,card_image_of_injective _ q.injective,
    rename_hits,rename_card]

lemma Birth.rename (h : Birth A X D) :
    Birth (CapGeometry.rename q A) (X.image q) (D.image q) := by
  refine ⟨(image_subset_image_iff q.injective).mpr h.1,fun S => ?_⟩
  have he : (S.image q.symm).image q = S := by simp [image_image]
  rw [← he,image_subset_image_iff q.injective,image_subset_image_iff q.injective]
  intro hs
  rw [← h.2 _ hs]
  constructor
  · rintro ⟨Y,hY,h'⟩
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hY
    exact ⟨U,hU,(image_subset_image_iff q.injective).mp h'⟩
  rintro ⟨Y,hY,h'⟩
  exact ⟨_,(in_rename q).mpr hY,(image_subset_image_iff q.injective).mpr h'⟩

lemma Narrow.rename (h : Narrow A) : Narrow (CapGeometry.rename q A) := by
  induction h with
  | empty => rw [CapGeometry.rename,image_empty];exact .empty
  | @add A X D _ hx hn hb hd ih =>
    have he : CapGeometry.rename q (insert X A) =
        insert (X.image q) (CapGeometry.rename q A) := image_insert _ _ _
    rw [he]
    exact .add ih ((card_image_of_injective _ q.injective).trans hx)
      (mt (in_rename q).mp hn) (hb.rename q)
      ((card_image_of_injective _ q.injective).le.trans hd)

end RankCompetition.NR01.Odd.Ten.CapGeometry
