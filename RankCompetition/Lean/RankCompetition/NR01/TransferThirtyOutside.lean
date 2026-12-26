module

public import RankCompetition.NR01.TransferThirtyCount

/-! A move starting in a block and ending outside the
block must use a label absent everywhere on it. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Odd.Thirty

namespace Block

variable {F : System} {i j : Site} {k : Label} (P : Block F)

def rest := (P.base ∪ P.C.image P.tag)ᶜ

lemma rest_card : P.rest.card = 9 - (3 + P.C.card) := by
  have hd : Disjoint P.base (P.C.image P.tag) := by
    refine disjoint_left.mpr fun l hl ht => ?_
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact (P.tagged hi).1 hl
  have hm : (P.C.image P.tag).card = P.C.card :=
    card_image_of_injOn (fun _ hi _ hj he => P.tag_inj hi hj he)
  rw [rest,card_compl,card_union_of_disjoint hd,hm,P.size,Fintype.card_fin]

lemma outside (hi : i ∈ P.C) (hj : j ∉ P.C) (hs : F.X.Step i j k) : k ∈ P.rest := by
  apply mem_compl.mpr
  intro ht
  rcases mem_union.mp ht with hb|hu
  · exact hs.1 (mem_common.mp hi hb)
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
  have hn : i ≠ w := fun e => hs.1 (e.symm ▸ P.tag_mem hw)
  exact hj ((P.step hi hw hn).unique hs ▸ hw)

lemma absent (hk : k ∈ P.rest) (hi : i ∈ P.C) : k ∉ F.X.mask i := by
  rw [(P.tagged hi).2]
  intro hh
  apply (mem_compl.mp hk)
  rcases mem_insert.mp hh with h|h
  · exact mem_union_right _ (mem_image.mpr ⟨i,hi,h.symm⟩)
  exact mem_union_left _ h

lemma external (hk : k ∈ P.rest) (hs : F.X.Step i j k) : j ∉ P.C :=
  fun hj => P.absent hk hj hs.2.1

end Block

end RankCompetition.NR01.Odd.Thirty
