module

public import RankCompetition.NR01.TransferTenRim

/-! Recover the original family by appending the chosen label
to the four-element boundary sets. No orbit choices remain. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.CapGeometry
open RankCompetition.NR01.Odd.Slice

variable {W : Submodule ℝ V10} {b : V10} {a : Fin 10}

def projectSet (a : Fin 10) (S : Finset (Fin 10)) :=
  univ.filter fun j : Fin 9 => a.succAbove j ∈ S

def restore (a : Fin 10) (T : Finset (Fin 9)) := insert a (T.image a.succAbove)

lemma restore_projectSet {S : Finset (Fin 10)} (h : a ∈ S) :
    restore a (projectSet a S) = S := by
  ext i
  rw [restore,mem_insert,mem_image]
  constructor
  · rintro (rfl|⟨j,hj,rfl⟩)
    · exact h
    exact (mem_filter.mp hj).2
  intro hi
  by_cases he : i = a
  · exact .inl he
  obtain ⟨j,rfl⟩ := remaining he
  exact .inr ⟨j,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩

lemma restore_inj (a : Fin 10) : Function.Injective (restore a) := by
  intro S T h
  have he := congrArg (fun U : Finset (Fin 10) => U.erase a) h
  simp only [restore,erase_insert (not_removed _ _)] at he
  exact image_injective Fin.succAbove_right_injective he

namespace Deletion
variable (R : Deletion W b a)

lemma rebuild (H : Input W b) :
    masks W b = (R.above.image (fun S => S.image a.succAbove)) ∪
      ((rim R.below).image (restore a)) := by
  ext S
  rw [mem_union,mem_image,mem_image]
  constructor
  · intro h
    by_cases ha : a ∈ S
    · have he := restore_projectSet ha
      refine .inr ⟨_,(R.rim_iff H _).mpr ?_,he⟩
      change restore a (projectSet a S) ∈ masks W b
      rw [he]
      exact h
    obtain ⟨x,rfl⟩ := mem_masks.mp h
    obtain ⟨T,hT,he⟩ := R.get_above x ha
    exact .inl ⟨T,hT,he.symm⟩
  rintro (⟨T,hT,rfl⟩|⟨T,hT,rfl⟩)
  · exact (R.correspondence _).mpr hT
  exact (R.rim_iff H _).mp hT

lemma rim_count (H : Input W b) : (rim R.below).card = (fixedAt W b a).card := by
  have hd : Disjoint (R.above.image (fun S => S.image a.succAbove)) ((rim R.below).image (restore a)) := by
    apply disjoint_left.mpr
    intro S hs ht
    obtain ⟨T,_,rfl⟩ := mem_image.mp hs
    obtain ⟨U,_,he⟩ := mem_image.mp ht
    exact not_removed a T (by rw [← he];exact mem_insert_self _ _)
  have he := congrArg Finset.card (R.rebuild H)
  rw [masks_card,card_union_of_disjoint hd,
    card_image_of_injective _ (image_injective Fin.succAbove_right_injective),
    card_image_of_injective _ (restore_inj a)] at he
  have hh := R.kept_count
  omega

lemma total_count (H : Input W b) :
    Fintype.card (Points W b) + R.below.card =
      Fintype.card (Points R.U R.c) + (rim R.below).card := by
  have he := congrArg Finset.card R.partition
  rw [masks_card,card_union_of_disjoint R.separate] at he
  rw [R.rim_count H]
  have hh := R.kept_count
  omega

end Deletion

end RankCompetition.NR01.Odd.Ten.CapGeometry
