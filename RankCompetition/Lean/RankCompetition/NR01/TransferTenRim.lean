module

public import RankCompetition.NR01.TransferTenRidge
public import RankCompetition.NR01.TransferTenThrough

/-! The four-label boundary of the removed family consists
exactly of the old vertices on the cutting facet after
erasing its label. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.CapGeometry
open RankCompetition.NR01.Odd.Slice

variable {W : Submodule ℝ V10} {b : V10} {a : Fin 10}

namespace Deletion
variable (R : Deletion W b a)

lemma old_of_five (H : Input W b) {T : Finset (Fin 9)} (hT : T.card = 4)
    {X : Finset (Fin 10)} (hx : X ∈ masks W b) (ha : a ∈ X)
    (ht : T.image a.succAbove ⊆ X) : insert a (T.image a.succAbove) = X := by
  refine eq_of_subset_of_card_le (insert_subset ha ht) ?_
  rw [card_insert_of_notMem (not_removed _ _),card_image_of_injective _ Fin.succAbove_right_injective,
    hT,complete H.gen H.dim _ hx]

lemma old_hits (H : Input W b) {T : Finset (Fin 9)} (hT : T.card = 4) :
    hits (masks W b) (T.image a.succAbove) =
      ((hits R.above T).image (fun X => X.image a.succAbove)) ∪
      ({insert a (T.image a.succAbove)} ∩ masks W b) := by
  ext X
  rw [mem_hits,mem_union,mem_inter,mem_singleton,mem_image]
  constructor
  · rintro ⟨hx,hs⟩
    by_cases ha : a ∈ X
    · exact Or.inr ⟨(old_of_five H hT hx ha hs).symm,hx⟩
    obtain ⟨x,rfl⟩ := mem_masks.mp hx
    obtain ⟨S,hS,he⟩ := R.get_above x ha
    rw [he] at hs
    exact Or.inl ⟨S,mem_hits.mpr ⟨hS,(image_subset_image_iff Fin.succAbove_right_injective).mp hs⟩,
      he.symm⟩
  rintro (⟨S,hS,rfl⟩|⟨rfl,hx⟩)
  · exact ⟨(R.correspondence _).mpr (mem_hits.mp hS).1,
      (image_subset_image_iff Fin.succAbove_right_injective).mpr (mem_hits.mp hS).2⟩
  exact ⟨hx,subset_insert _ _⟩

lemma old_count (H : Input W b) {T : Finset (Fin 9)} (hT : T.card = 4) :
    (hits (masks W b) (T.image a.succAbove)).card = (hits R.above T).card +
      if insert a (T.image a.succAbove) ∈ masks W b then 1 else 0 := by
  rw [R.old_hits H hT,card_union_of_disjoint,
    card_image_of_injective _ (image_injective Fin.succAbove_right_injective)]
  · by_cases h : insert a (T.image a.succAbove) ∈ masks W b
    · rw [inter_eq_left.mpr (singleton_subset_iff.mpr h),card_singleton,ite_eq_left h]
    rw [disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr h),card_empty,ite_eq_right h]
  apply disjoint_left.mpr
  intro X hx hu
  obtain ⟨S,_,rfl⟩ := mem_image.mp hx
  have he := mem_singleton.mp (mem_inter.mp hu).1
  exact not_removed a S (by rw [he];simp)

lemma rim_iff (H : Input W b) (T : Finset (Fin 9)) :
    T ∈ rim R.below ↔ insert a (T.image a.succAbove) ∈ masks W b := by
  have hx : insert a (T.image a.succAbove) ∈ masks W b → T.card = 4 := by
    intro h
    have hc := complete H.gen H.dim _ h
    rw [card_insert_of_notMem (not_removed _ _),card_image_of_injective _
      Fin.succAbove_right_injective] at hc
    omega
  rw [mem_rim]
  by_cases ht : T.card = 4
  · have hc : (T.image a.succAbove).card = 4 := by
      rw [card_image_of_injective _ Fin.succAbove_right_injective,ht]
    have h := R.old_count H ht
    have h' := hits_add R.separate T
    rw [R.partition] at h'
    have hu := ridge_two H.gen H.ray H.dim hc
    have hv := ridge_two R.gen R.ray R.dim ht
    split_ifs at h
    · rename_i hh
      exact iff_of_true ⟨ht,by omega⟩ hh
    rename_i hh
    exact iff_of_false (fun e => by have := e.2;omega) hh
  exact iff_of_false (fun h => ht h.1) (mt hx ht)

lemma kept_count :
    R.above.card + (fixedAt W b a).card = Fintype.card (Points W b) := by
  have hm : R.above.image (fun S => S.image a.succAbove) =
      (fixedAt W b a)ᶜ.image (fun x => active x.val) := by
    ext S
    rw [mem_image,mem_image]
    constructor
    · rintro ⟨T,hT,rfl⟩
      obtain ⟨x,hx⟩ := mem_masks.mp ((R.correspondence _).mpr hT)
      exact ⟨x,mem_compl.mpr (by rw [mem_fixedAt,hx];exact not_removed _ _),hx⟩
    rintro ⟨x,hx,rfl⟩
    obtain ⟨T,hT,he⟩ := R.get_above x ((not_congr mem_fixedAt).mp (mem_compl.mp hx))
    exact ⟨T,hT,he.symm⟩
  have he := congrArg Finset.card hm
  rw [card_image_of_injective _ (image_injective Fin.succAbove_right_injective),
    card_image_of_injective _ (active_injective W b)] at he
  rw [he,card_compl]
  exact Nat.sub_add_cancel (card_le_univ _)

end Deletion

end RankCompetition.NR01.Odd.Ten.CapGeometry
