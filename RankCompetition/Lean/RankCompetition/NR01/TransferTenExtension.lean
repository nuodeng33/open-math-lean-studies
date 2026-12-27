module

public import RankCompetition.NR01.TransferTenSeed
public import RankCompetition.NR01.TransferTenRebuild
public import RankCompetition.NR01.TransferTenSelect

/-! Extend a permutation of the old nine labels by sending the
cutting facet to the last position. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.CapGeometry
open RankCompetition.NR01.Odd.Slice

def augment (a : Fin 10) (q : Equiv.Perm (Fin 9)) : Equiv.Perm (Fin 10) :=
  (finSuccEquiv' a).trans ((Equiv.optionCongr q).trans finSuccEquivLast.symm)

lemma augment_at (a : Fin 10) (q : Equiv.Perm (Fin 9)) :
    augment a q a = Fin.last 9 := by
  rw [augment,Equiv.trans_apply,finSuccEquiv'_at,Equiv.trans_apply]
  exact finSuccEquivLast_symm_none

lemma augment_other (a : Fin 10) (q : Equiv.Perm (Fin 9)) (i : Fin 9) :
    augment a q (a.succAbove i) = (q i).castSucc := by
  rw [augment,Equiv.trans_apply,finSuccEquiv'_succAbove,Equiv.trans_apply]
  exact finSuccEquivLast_symm_some _

def raised (T : Finset (Fin 9)) := insert (Fin.last 9) (T.image Fin.castSucc)

def boardSets (p : Fin 276) (S : Finset (Seat p)) : Collection (Fin 10) :=
  ((cells p Sᶜ).image fun T => T.image Fin.castSucc) ∪ ((rim (cells p S)).image raised)

def encoded (W : Submodule ℝ V10) (b : V10) (π : Equiv.Perm (Fin 10)) :=
  univ.image (fun x : Points W b => (active x.val).image π)

variable {W : Submodule ℝ V10} {b : V10} {a : Fin 10}

lemma encoded_masks (π : Equiv.Perm (Fin 10)) :
    encoded W b π = (masks W b).image (fun X => X.image π) := by
  ext S
  rw [encoded,mem_image,mem_image]
  simp only [mem_masks,mem_univ,true_and]
  exact ⟨fun ⟨x,hx⟩ => ⟨_,⟨x,rfl⟩,hx⟩,by rintro ⟨_,⟨x,rfl⟩,hx⟩;exact ⟨x,hx⟩⟩

lemma encode_frequency (π : Equiv.Perm (Fin 10)) (i : Fin 10) :
    frequency (encoded W b π) (π i) = (fixedAt W b i).card := by
  have he : (encoded W b π).filter (fun S => π i ∈ S) =
      ((masks W b).filter (fun X => i ∈ X)).image (fun X => X.image π) := by
    ext S
    rw [mem_filter,encoded_masks,mem_image,mem_image]
    constructor
    · rintro ⟨⟨X,hX,rfl⟩,h⟩
      exact ⟨X,mem_filter.mpr ⟨hX,π.injective.mem_finset_image.mp h⟩,rfl⟩
    rintro ⟨X,hX,rfl⟩
    obtain ⟨hx,hi⟩ := mem_filter.mp hX
    exact ⟨⟨X,hx,rfl⟩,mem_image_of_mem π hi⟩
  rw [frequency,he,card_image_of_injective _ (image_injective π.injective),← frequency_eq]
  rfl

namespace Deletion.Roster
variable {R : Deletion W b a} {p : Fin 276} (D : Roster R p)

lemma reconstruction (H : Input W b) :
    encoded W b (augment a D.q) = boardSets p D.removed := by
  rw [encoded_masks,R.rebuild H,image_union,boardSets,D.above_eq,D.below_eq,rename_rim]
  have he (X : Finset (Fin 9)) :
      (X.image a.succAbove).image (augment a D.q) = (X.image D.q).image Fin.castSucc := by
    rw [image_image,image_image]
    exact image_congr fun i _ => augment_other _ _ _
  apply congrArg₂ (fun A B : Collection (Fin 10) => A ∪ B)
  · rw [rename,image_image,image_image]
    exact image_congr fun X _ => he X
  rw [rename,image_image,image_image]
  exact image_congr fun X _ => by
    change (insert a (X.image a.succAbove)).image (augment a D.q) = raised (X.image D.q)
    rw [image_insert,augment_at,he,raised]

end Deletion.Roster

end RankCompetition.NR01.Odd.Ten.CapGeometry
