module

public import RankCompetition.NR01.ShadowWarp

/-!
# Edges and labels of the eight-vertex three-face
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


theorem warp_hit (hw : D.Warped F k) (r : Fin 5) :
    D.d 3 ∈ active (D.out F k r).val := by
  fin_cases r
  · exact hw.zero ▸ D.entered F hw.member 0
  · exact hw.one ▸ D.entered F hw.member 1
  · exact D.out_second F hw.member 2
  · exact D.out_first F hw.member 3
  exact hw.four ▸ D.entered F hw.member 4

theorem warp_other (h : Short W b) (hw : D.Warped F k) {x : Points W b}
    (hx : S.erase k ⊆ active x.val) (hk : k ∉ active x.val) (hd : D.d 3 ∈ active x.val) :
    x = D.out F k 0 ∨ x = D.out F k 1 ∨ x = D.out F k 4 := by
  have hm := hw.member
  have h01 : D.out F k 0 ≠ D.out F k 1 := fun e =>
    (by decide : (3:Fin 5) ≠ 2) (D.injective (hw.zero.symm.trans ((D.ear_iff F hm 0).mp e)))
  have h04 : D.out F k 0 ≠ D.out F k 4 := fun e =>
    (by decide : (3:Fin 5) ≠ 1) (D.injective (hw.four.symm.trans ((D.ear_iff F hm 4).mp e.symm)))
  have h14 : D.out F k 1 ≠ D.out F k 4 := by
    intro e
    have he := D.out_first F hm 1
    rw [e,D.out_has F hm,hw.four,D.injective.eq_iff] at he
    exact (by decide : ¬ ((1:Fin 5) = 3 ∨ 1 = (4:Fin 5) ∨ (1:Fin 5) = 4+1)) he
  let T := insert (D.d 3) (S.erase k)
  let Y := ({D.out F k 0,D.out F k 1,D.out F k 4,D.pt 2,D.pt 3} : Finset (Points W b))
  have hy : Y.card = 5 := by
    have hn := D.out_interior F hm
    have h23 : D.pt 2 ≠ D.pt 3 := D.pt_injective.ne (by decide)
    unfold Y
    rw [card_insert_of_notMem (by simp [h01,h04,hn]),
      card_insert_of_notMem (by simp [h14,hn]),card_insert_of_notMem (by simp [hn]),
      card_insert_of_notMem (by simp [h23]),card_singleton]
  have ho (r : Fin 5) : D.out F k r ∈ FiveSlice.onFace W b T :=
    FiveSlice.mem_onFace.mpr (insert_subset (D.warp_hit F hw r) (D.out_preserves F hm _))
  have hy' : Y = FiveSlice.onFace W b T := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (ho 0) (insert_subset (ho 1) (insert_subset (ho 4)
        (insert_subset (FiveSlice.mem_onFace.mpr
          (insert_subset (D.second 2) ((erase_subset _ _).trans (D.mem 2))))
        (singleton_subset_iff.mpr (FiveSlice.mem_onFace.mpr
          (insert_subset (D.first 3) ((erase_subset _ _).trans (D.mem 3))))))))
    rw [hy]
    exact h (D.face_size hm _)
  have h' : x ∈ Y := by rw [hy']; exact FiveSlice.mem_onFace.mpr (insert_subset hd hx)
  simp only [Y,mem_insert,mem_singleton] at h'
  rcases h' with h'|h'|h'|rfl|rfl
  · exact Or.inl h'
  · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr h')
  · exact (hk (D.mem _ hm)).elim
  exact (hk (D.mem _ hm)).elim

theorem warp_side (h : Short W b) (hw : D.Warped F k)
    {x : Points W b} (hx : S.erase k ⊆ active x.val) :
    k ∈ active x.val ∨ D.d 3 ∈ active x.val := by
  have hm := hw.member
  have hb (r : Fin 5) (he : D.tip F k r = D.d 3) :
      k ∈ active (F.next (D.out F k r) (D.d 3)).val := by
    rw [← he]
    exact (F.back (D.mem r hm)).symm ▸ D.mem r hm
  refine F.face_induction (fun z => k ∈ active z.val ∨ D.d 3 ∈ active z.val)
    ((erase_subset k S).trans (D.mem 0)) (Or.inl (D.mem 0 hm)) ?_ hx
  intro z hz h' i hi _
  by_cases hk : k ∈ active z.val
  · by_cases e : k = i
    · subst i
      have hs := insert_subset hk hz
      rw [insert_erase hm] at hs
      obtain ⟨r,rfl⟩ := D.covers F hs
      exact Or.inr (D.warp_hit F hw r)
    exact Or.inl (F.keeps hi hk e)
  have hd := h'.resolve_left hk
  by_cases e : D.d 3 = i
  · subst i
    apply Or.inl
    rcases D.warp_other F h hw hz hk hd with rfl|rfl|rfl
    · exact hb _ hw.zero
    · exact hb _ hw.one
    exact hb _ hw.four
  exact Or.inr (F.keeps hi hd e)

theorem warp_subset (h : Short W b) (hw : D.Warped F k)
    {x : Points W b} (hx : S.erase k ⊆ active x.val) :
    active x.val ⊆ D.ringLabels := by
  rcases D.warp_side F h hw hx with hk|hd
  · have hs := insert_subset hk hx
    rw [insert_erase hw.member] at hs
    obtain ⟨r,rfl⟩ := D.covers F hs
    rw [D.act]
    exact insert_subset (D.ring_mem.mpr (Or.inr ⟨r,rfl⟩))
      (insert_subset (D.ring_mem.mpr (Or.inr ⟨r+1,rfl⟩)) subset_union_left)
  exact D.opposite_cover F h hw.member hw.zero hx hd

theorem warp_entry (hw : D.Warped F k) (r : Fin 5) :
    D.tip F k r = D.d 3 ∨ D.tip F k r = D.d 1 ∨ D.tip F k r = D.d 0 := by
  fin_cases r
  · exact Or.inl hw.zero
  · exact Or.inl hw.one
  · exact Or.inr (Or.inl hw.two)
  · exact Or.inr (Or.inr hw.three)
  exact Or.inl hw.four

theorem warp_no_ear (hi : F.Isolated) (hw : D.Warped F k) (hl : l ∈ S) (hne : k ≠ l)
    (i : Fin 5) : i ∉ D.starts F l := by
  intro he
  have h1 := D.warp_left F hw
  have h3 := D.warp_right F hw
  fin_cases i
  · exact D.interlace F hi hl hw.member he h1
  · exact hne (D.separated F hi hl hw.member he h1)
  · exact D.interlace F hi hw.member hl h1 he
  · exact hne (D.separated F hi hl hw.member he h3)
  exact D.interlace F hi hw.member hl h3 he

theorem warp_spare (h : Short W b) (hi : F.Isolated) (hw : D.Warped F k) (hl : l ∈ S)
    (hne : k ≠ l) (i : Fin 5) : D.tip F l i ∉ D.ringLabels := by
  intro h'
  obtain ⟨r,hr⟩ := (D.ring_mem.mp h').resolve_left (D.tip_off F hl _)
  have hs : r ≠ i := fun e => (D.tip_fresh F hl _).1 (e ▸ hr.symm)
  have ht : r ≠ i+1 := fun e => (D.tip_fresh F hl _).2 (e ▸ hr.symm)
  have hu : r ≠ i+1+1 := fun e => D.warp_no_ear F hi hw hl hne i
    ((D.mem_starts F).mpr ((D.ear_iff F hl _).mpr (e ▸ hr.symm)))
  have hv : r ≠ i-1 := by
    intro e
    apply D.warp_no_ear F hi hw hl hne (i-1)
    apply (D.back_tip F hl _).mp
    rw [sub_add_cancel]
    exact e ▸ hr.symm
  have tab : ∀ a c : Fin 5, a ≠ c → a ≠ c+1 → a ≠ c+1+1 → a ≠ c-1 → a = c+3 := by decide
  have hr' : (D.rotate i).tip F l 0 = (D.rotate i).d 3 := by
    rw [D.rotate_tip,add_zero,← hr,tab r i hs ht hu hv]
    rfl
  have he := (D.rotate i).warp_left F ((D.rotate i).warp F h hl hr')
  apply D.warp_no_ear F hi hw hl hne (i+1)
  apply (D.mem_starts F).mpr
  rw [add_assoc]
  exact ((D.rotate i).mem_starts F).mp he


end Belt
end RankCompetition.NR01.Odd.Slice
