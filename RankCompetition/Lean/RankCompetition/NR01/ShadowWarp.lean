module

public import RankCompetition.NR01.ShadowPentagon

/-!
# A far tip forces two triangular ears in a pentagon
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace Belt

variable {S : Finset I} (F : FiveSlice W b) (D : Belt W b S 5) {u k l : I}


include D in
theorem lower_size (hk : k ∈ S) : (S.erase k).card = 2 := by
  have := card_erase_add_one hk
  have := D.size
  omega

include F in
theorem ring_vertex (x : Points W b) (hk : k ∈ S) :
    k ∈ active x.val ∨ ∃ r, D.d r ∈ active x.val := by
  by_contra! h
  have hsub : active x.val ⊆ D.ringLabelsᶜ ∪ (S.erase k) := by
    intro i hi
    by_cases hi' : i ∈ D.ringLabels
    · rcases D.ring_mem.mp hi' with hi'|⟨r,rfl⟩
      · exact mem_union_right _ (mem_erase.mpr ⟨fun e => h.1 (e ▸ hi),hi'⟩)
      exact (h.2 _ hi).elim
    exact mem_union_left _ (mem_compl.mpr hi')
  have he := (card_le_card hsub).trans (card_union_le _ _)
  rw [F.full.card,card_compl,D.ring_size,F.labels,D.lower_size hk] at he
  omega

theorem ring_all (h : Short W b) (hk : k ∈ S) (he : ∀ i : Fin 5, D.tip F k i = D.d (i+3))
    {x : Points W b} (hx : S.erase k ⊆ active x.val) :
    active x.val ⊆ D.ringLabels := by
  rcases D.ring_vertex F x hk with hx'|⟨r,hr⟩
  · have hS := insert_subset hx' hx
    rw [insert_erase hk] at hS
    obtain ⟨r,rfl⟩ := D.covers F hS
    rw [D.act]
    exact insert_subset (D.ring_mem.mpr (Or.inr ⟨r,rfl⟩))
      (insert_subset (D.ring_mem.mpr (Or.inr ⟨r+1,rfl⟩)) subset_union_left)
  have h0 : (D.rotate (r-3)).tip F k 0 = (D.rotate (r-3)).d 3 := by
    rw [D.rotate_tip,add_zero,he]
    rfl
  have h3 : (D.rotate (r-3)).d 3 ∈ active x.val := by
    change D.d (r-3+3) ∈ _
    rw [sub_add_cancel]
    exact hr
  intro i hi
  rcases (D.rotate (r-3)).ring_mem.mp
      ((D.rotate (r-3)).opposite_cover F h hk h0 hx h3 hi) with hi'|⟨s,hs⟩
  · exact D.ring_mem.mpr (Or.inl hi')
  exact D.ring_mem.mpr (Or.inr ⟨r-3+s,hs⟩)

theorem no_all_far (h : Short W b) (hk : k ∈ S) (he : ∀ i : Fin 5, D.tip F k i = D.d (i+3)) :
    False := by
  have hsub : FiveSlice.used W b (S.erase k) ⊆ D.ringLabels \ S.erase k := by
    intro i hi
    obtain ⟨hn,x,hi',hx⟩ := FiveSlice.mem_used.mp hi
    exact mem_sdiff.mpr ⟨D.ring_all F h hk he hx hi',hn⟩
  have hs := card_le_card hsub
  rw [card_sdiff_of_subset (show S.erase k ⊆ D.ringLabels from (erase_subset _ _).trans subset_union_left),
    D.ring_size,D.lower_size hk] at hs
  have hl := D.length_bound F hk
  have hem : D.starts F k = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro r hr
    have ht := (D.ear_iff F hk r).mp ((D.mem_starts F).mp hr)
    rw [he,D.injective.eq_iff] at ht
    exact (by decide : ∀ i : Fin 5, i+3 ≠ i+1+1) r ht
  rw [hem,card_empty] at hl
  have := F.two_count (D.lower_size hk)
  omega

structure Warped (k : I) : Prop where
  member : k ∈ S
  zero : D.tip F k 0 = D.d 3
  one : D.tip F k 1 = D.d 3
  two : D.tip F k 2 = D.d 1
  three : D.tip F k 3 = D.d 0
  four : D.tip F k 4 = D.d 3

theorem warp (h : Short W b) (hk : k ∈ S) (he : D.tip F k 0 = D.d 3) :
    D.Warped F k := by
  rcases D.opposite_tips F h hk he with ⟨h2,h3⟩|⟨h2,h3⟩
  · have h1 := (D.ear_iff F hk 1).mp ((D.mem_starts F).mp ((D.back_tip F hk 1).mp h2))
    have h4 := (D.back_tip F hk 3).mpr ((D.mem_starts F).mpr ((D.ear_iff F hk 3).mpr h3))
    exact ⟨hk,he,h1,h2,h3,h4⟩
  exfalso
  have h4 : D.tip F k 4 = D.d 2 := by
    rcases (D.rotate 2).opposite_tips F h hk h2 with ha|ha
    · have h' : D.tip F k 0 = D.d 2 := ha.2
      exact ((by decide : (3:Fin 5) ≠ 2) (D.injective (he.symm.trans h'))).elim
    exact ha.1
  have h1 : D.tip F k 1 = D.d 4 := by
    rcases (D.rotate 3).opposite_tips F h hk h3 with ha|ha
    · have h' : D.tip F k 0 = D.d 4 := ha.1
      exact ((by decide : (3:Fin 5) ≠ 4) (D.injective (he.symm.trans h'))).elim
    exact ha.2
  apply D.no_all_far F h hk
  intro i
  fin_cases i
  · exact he
  · exact h1
  · exact h2
  · exact h3
  exact h4

theorem warp_left (hw : D.Warped F k) : 1 ∈ D.starts F k :=
  (D.mem_starts F).mpr ((D.ear_iff F hw.member 1).mpr hw.one)

theorem warp_right (hw : D.Warped F k) : 3 ∈ D.starts F k :=
  (D.mem_starts F).mpr ((D.ear_iff F hw.member 3).mpr hw.three)


end Belt
end RankCompetition.NR01.Odd.Slice
