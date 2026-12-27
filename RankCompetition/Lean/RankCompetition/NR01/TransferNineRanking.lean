module

public import RankCompetition.NR01.TransferNineRecover

/-! Choosing a label of greatest occurrence leaves at most
six omitted triples. Every remaining mask is then fixed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine

variable {W : Submodule ℝ Vector} {b : Vector} {e : Equiv.Perm Label}

def frequency (W : Submodule ℝ Vector) (b : Vector) (i : Label) :=
  (univ.filter fun v : Points W b => i ∈ liveSet v).card

lemma change_frequency (i : Label) :
    (usingLabel (family W b e) i).card = frequency W b (e i) := by
  have he : usingLabel (family W b e) i =
      (univ.filter fun v : Points W b => e i ∈ liveSet v).image (mask e) := by
    ext S
    constructor
    · intro hs
      obtain ⟨hs,hi⟩ := mem_filter.mp hs
      obtain ⟨x,rfl⟩ := mem_family.mp hs
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,mem_mask.mp hi⟩,rfl⟩
    intro hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    exact mem_filter.mpr ⟨mem_family.mpr ⟨x,rfl⟩,mem_mask.mpr (mem_filter.mp hx).2⟩
  rw [he,card_image_of_injective _ (mask_inj _)]
  rfl

theorem ranked (F : NineSlice W b) :
    ∃ (e : Equiv.Perm Label) (a : Bool) (L : List ℕ),
      Ranked (family W b e) ∧ L.Sublist (pool a) ∧ L.Nodup ∧
      (usingLabel (family W b e) 8).card = L.length ∧ 14 ≤ L.length ∧
      word (family W b e) = columns L := by
  obtain ⟨l,_,hl⟩ := univ.exists_max_image (frequency W b) univ_nonempty
  obtain ⟨e,a,he,hp⟩ := projected F.full l
  let V := family W b e
  have hr : Ranked V := by
    intro i
    unfold V
    rw [change_frequency,change_frequency,he]
    exact hl (e i) (mem_univ _)
  let P := (tops V).image code
  let L := (pool a).filter (fun i => decide (i ∈ P))
  have hnd : L.Nodup := List.Nodup.filter _ ((by decide : ∀ i, (pool i).Nodup) a)
  have hL : L.toFinset = P := by
    ext i
    simp only [L,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    refine ⟨fun h => h.2,fun hi => ⟨?_,hi⟩⟩
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hi
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hT
    obtain ⟨hS,h₈⟩ := mem_filter.mp hS
    obtain ⟨v,rfl⟩ := mem_family.mp hS
    exact hp v h₈
  have hc : (usingLabel V 8).card = L.length := by
    rw [← List.toFinset_card_of_nodup hnd,hL]
    unfold P
    rw [card_image_of_injective _ code_inj,top_count]
  have hv := (regular (layer F) e).large hr
  rw [family_size,F.full.size,hc] at hv
  exact ⟨e,a,L,hr,List.filter_sublist,hnd,hc,by omega,(regular (layer F) e).recover hnd hL⟩

end RankCompetition.NR01.Odd.Nine
