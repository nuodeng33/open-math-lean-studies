module

public import RankCompetition.NR01.TransferNineRanking

/-! A fixed triple occurs in at most four masks. With five
occurrences, the facet of the remaining label would be
closed under every pivot in that facet, in conflict with
pair coverage. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine

variable {W : Submodule ℝ Vector} {b : Vector} (F : Layer W b) (e : Equiv.Perm Label)

def containing (V : Family) (E : Pattern) := V.filter fun A => E ⊆ A

lemma mask_next {x : Points W b} {i : Label} (hi : e i ∈ active x.val) :
    i ∈ mask e (F.next x (e i)) ∧ mask e (F.next x (e i)) ⊆ insert i (mask e x) := by
  refine ⟨mem_mask.mpr (mem_compl.mpr (F.omits hi)),?_⟩
  intro j hj
  by_cases h : j = i
  · exact mem_insert.mpr (.inl h)
  exact mem_insert_of_mem (mem_mask.mpr (mem_compl.mpr fun h' =>
    (mem_compl.mp (mem_mask.mp hj)) (F.keeps hi h' (e.injective.ne h))))

include F in
theorem common_bound (E : Pattern) (he : E.card = 3) :
    (containing (family W b e) E).card ≤ 4 := by
  let V := family W b e
  let U := Eᶜ.filter fun l => insert l E ∈ V
  have hr : Regular V := regular F e
  have hs (A : Pattern) (ha : A ∈ V) (hh : E ⊆ A) :
      ∃ i ∈ U, A = insert i E := by
    obtain ⟨i,hi,hn⟩ := exists_mem_notMem_of_card_lt_card
      (by rw [he,hr.four _ ha];decide : E.card < A.card)
    have hy : A = insert i E := (eq_of_subset_of_card_le (insert_subset hi hh)
      (by rw [hr.four _ ha,card_insert_of_notMem hn,he])).symm
    exact ⟨i,mem_filter.mpr ⟨mem_compl.mpr hn,hy ▸ ha⟩,hy⟩
  by_contra! ht
  have hu : 5 ≤ U.card := by
    have hh : containing V E ⊆ U.image (fun i => insert i E) := by
      intro A ha
      obtain ⟨ha,he⟩ := mem_filter.mp ha
      obtain ⟨i,hi,h⟩ := hs A ha he
      exact mem_image.mpr ⟨i,hi,h.symm⟩
    exact (show 5 ≤ (containing V E).card from ht).trans ((card_le_card hh).trans card_image_le)
  have hex : Eᶜ.Nonempty := card_pos.mp (by rw [card_compl,Fintype.card_fin,he];decide)
  have hl : ∃ l ∉ E, ∀ i ∉ E, i ≠ l → i ∈ U := by
    by_cases h : Eᶜ ⊆ U
    · obtain ⟨l,hl⟩ := hex
      exact ⟨l,mem_compl.mp hl,fun _ hi _ => h (mem_compl.mpr hi)⟩
    obtain ⟨l,hl,hn⟩ := not_subset.mp h
    have hh : insert l U = Eᶜ := eq_of_subset_of_card_le
      (insert_subset hl (filter_subset _ _)) (by
        rw [card_insert_of_notMem hn,card_compl,Fintype.card_fin,he];omega)
    exact ⟨l,mem_compl.mp hl,fun i hi h =>
      (mem_insert.mp (hh.symm ▸ mem_compl.mpr hi)).resolve_left h⟩
  obtain ⟨l,hl,hfull⟩ := hl
  have hl' : e l ∉ E.image e := by
    intro hm
    obtain ⟨z,hz,he⟩ := mem_image.mp hm
    exact hl (e.injective he ▸ hz)
  obtain ⟨g,hg,y,hy⟩ := F.escape (e l) _ hl' (by rw [card_image_of_injective _ e.injective,he])
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hg
  obtain ⟨i,hi,hne⟩ := exists_mem_notMem_of_card_lt_card
    (by rw [card_singleton];omega : ({l}:Finset Label).card < U.card)
  obtain ⟨x,hx⟩ := mem_family.mp (mem_filter.mp hi).2
  have hxl : e l ∈ active x.val := by
    have hh : l ∉ mask e x := by rw [hx,mem_insert];simp [Ne.symm (mem_singleton.not.mp hne),hl]
    rw [mem_mask,liveSet,mem_compl,not_not] at hh
    exact hh
  have hy' : E ⊆ mask e y := by
    refine F.face_induction (fun v => E ⊆ mask e v) (singleton_subset_iff.mpr hxl)
      (by rw [hx];exact subset_insert _ _) ?_
      (singleton_subset_iff.mpr (hy (mem_insert_self _ _)))
    intro z _ hz k hk hn
    obtain ⟨j,rfl⟩ := e.surjective k
    have hj : j ∉ mask e z := fun h => mem_compl.mp (mem_mask.mp h) hk
    have hj' := hfull j (fun h => hj (hz h)) (fun h => hn (mem_singleton.mpr (congrArg e h)))
    obtain ⟨w,hw⟩ := mem_family.mp (mem_filter.mp hj').2
    have hne : w ≠ z := fun h => hj (by rw [← h,hw];exact mem_insert_self _ _)
    rw [neighbor F hj (show mask e w ⊆ insert j (mask e z) by
      rw [hw];exact insert_subset_insert _ hz) hne,hw]
    exact subset_insert _ _
  exact (mem_compl.mp (mem_mask.mp (hy' ha))) (hy (mem_insert_of_mem (mem_singleton_self _)))

end RankCompetition.NR01.Odd.Nine
