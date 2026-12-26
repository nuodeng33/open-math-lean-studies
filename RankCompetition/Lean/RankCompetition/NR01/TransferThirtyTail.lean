module

public import RankCompetition.NR01.TransferThirtySegment

/-! End segments have length three or four. Reflecting,
translating, and testing at an end may be done at any
of the positions on either side. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Odd.Thirty

namespace Block

variable {F : System} {z : Site} (P : Block F)

lemma no_long (h₁ : 29 ∈ P.C) (h₂ : 28 ∈ P.C) (h₃ : 27 ∈ P.C)
    (h₄ : 26 ∈ P.C) (h₅ : 25 ∈ P.C) : False := by
  have hs : ({0,1,2,3,4,5,6}:Finset Site) ⊆ P.D := by
    refine insert_subset P.pair.1 (insert_subset P.pair.2 (insert_subset ?_ (insert_subset ?_
      (insert_subset ?_ (insert_subset ?_ (singleton_subset_iff.mpr ?_))))))
    · exact P.sparse h₁ (Or.inr (by decide))
    · exact P.sparse h₂ (Or.inr (by decide))
    · exact P.sparse h₃ (Or.inr (by decide))
    · exact P.sparse h₄ (Or.inr (by decide))
    · exact P.sparse h₅ (Or.inr (by decide))
  exact (by decide : ¬({0,1,2,3,4,5,6}:Finset Site).card ≤ 6) ((card_le_card hs).trans P.small)

lemma end_exists : ∃ i ∈ P.C, i+1 ∉ P.C := by
  by_contra! h
  have h₁ : 1 ∈ P.C := h 0 P.zero
  have h₂ : 2 ∈ P.C := h 1 h₁
  have h₃ : 3 ∈ P.C := h 2 h₂
  have h₄ : 4 ∈ P.C := h 3 h₃
  have h₅ : 5 ∈ P.C := h 4 h₄
  exact P.reflect.no_long (P.reflect_c.mpr h₁) (P.reflect_c.mpr h₂)
    (P.reflect_c.mpr h₃) (P.reflect_c.mpr h₄) (P.reflect_c.mpr h₅)

lemma tail (hp : P.Touch) (hn : 1 ∉ P.C) (hz : F.Y.Step 0 z (P.tag 0)) :
    (P.C = {0,28,29} ∧ z = 3) ∨ (P.C = {0,27,28,29} ∧ z = 4) := by
  obtain ⟨a,ha,hu,hc⟩ := P.segment hp hn
  have he := P.final_row hp hn hz ha hc
  have hl : 26 ≤ a.val := by
    by_contra! hh
    apply P.no_long <;> rw [hc,Fin.le_def] <;> omega
  have hn' : a.val ≠ 26 := by
    intro h
    have hm : 29 ∈ P.C := (hc _).mpr (.inr (by rw [Fin.le_def];omega))
    have hh := P.mate_all hn hz hm
    rw [show z.val = 5 by omega] at hh
    exact (by decide : mate 5 (29:Site).val ≠ true) hh
  rcases (show a.val = 28 ∨ a.val = 27 by omega) with h|h
  · refine .inl ⟨?_,by apply Fin.ext;omega⟩
    ext i
    simp only [hc,mem_insert,mem_singleton,Fin.ext_iff,Fin.le_def]
    omega
  refine .inr ⟨?_,by apply Fin.ext;omega⟩
  ext i
  simp only [hc,mem_insert,mem_singleton,Fin.ext_iff,Fin.le_def]
  omega

lemma forward (hp : P.Touch) (hn : 29 ∉ P.C)
    (hz : F.reflect.Y.Step 0 z (P.reflect.tag 0)) :
    (P.C = {0,1,2} ∧ z = 3) ∨ (P.C = {0,1,2,3} ∧ z = 4) := by
  have hu : 1 ∉ P.reflect.C := fun h => hn (P.reflect_c.mp h)
  have he (i : Site) : i ∈ P.C ↔ 0-i ∈ P.reflect.C := by rw [P.reflect_c,sub_sub_cancel]
  rcases P.reflect.tail (P.reflect_touch hp) hu hz with ⟨h,rfl⟩|⟨h,rfl⟩
  · refine .inl ⟨?_,rfl⟩
    ext i
    rw [he,h]
    exact (by decide : ∀ j : Site, 0-j ∈ ({0,28,29}:Finset Site) ↔ j ∈ ({0,1,2}:Finset Site)) i
  refine .inr ⟨?_,rfl⟩
  ext i
  rw [he,h]
  exact (by decide : ∀ j : Site, 0-j ∈ ({0,27,28,29}:Finset Site) ↔ j ∈ ({0,1,2,3}:Finset Site)) i

end Block

end RankCompetition.NR01.Odd.Thirty
