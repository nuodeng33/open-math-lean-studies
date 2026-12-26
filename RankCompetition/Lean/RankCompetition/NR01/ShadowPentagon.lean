module

public import RankCompetition.NR01.ShadowNoHex

/-!
# The saturated face opposite a pentagonal pivot
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}


def Short (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) : Prop :=
  ∀ ⦃T : Finset I⦄, T.card = 3 → (FiveSlice.onFace W b T).card ≤ 5

namespace FiveSlice

variable (F : FiveSlice W b) {S U : Finset I} {x y : Points W b}

include F in
theorem hit_eight (hs : S.card = 3) (h : Short W b) (hu : U.card = 8)
    (hy : S ⊆ U) (hh : ∀ i ∈ U, ∃ z : Points W b, i ∈ active z.val ∧ S ⊆ active z.val)
    (hx : S ⊆ active x.val) : active x.val ⊆ U := by
  have he : U \ S = used W b S := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨him,hin⟩ := mem_sdiff.mp hi
      exact mem_used.mpr ⟨hin,hh i him⟩
    rw [card_sdiff_of_subset hy,hu,hs,← F.three_count hs]
    exact h hs
  intro i hi
  by_cases hs' : i ∈ S
  · exact hy hs'
  have h' : i ∈ used W b S := mem_used.mpr ⟨hs',x,hi,hx⟩
  rw [← he] at h'
  exact (mem_sdiff.mp h').1

end FiveSlice

namespace Belt

variable {S : Finset I} (F : FiveSlice W b) (D : Belt W b S 5) {u k l : I}

def ringLabels := S ∪ univ.image D.d

theorem ring_mem {i : I} : i ∈ D.ringLabels ↔ i ∈ S ∨ ∃ r, D.d r = i := by
  simp [ringLabels]

theorem ring_size : D.ringLabels.card = 8 := by
  have he : Disjoint S (univ.image D.d) := by
    refine disjoint_left.mpr ?_
    intro i hi hu
    obtain ⟨r,_,rfl⟩ := mem_image.mp hu
    exact D.off r hi
  rw [ringLabels, card_union_of_disjoint he,D.size,
    card_image_of_injective _ D.injective,card_univ,Fintype.card_fin]

theorem opposite_cover (h : Short W b) (hk : k ∈ S)
    (he : D.tip F k 0 = D.d 3) {x : Points W b}
    (hx : S.erase k ⊆ active x.val) (hd : D.d 3 ∈ active x.val) :
    active x.val ⊆ D.ringLabels := by
  let T := insert (D.d 3) (S.erase k)
  have h2 : T ⊆ active (D.pt 2).val :=
    insert_subset (D.second 2) ((erase_subset _ _).trans (D.mem _))
  have h3 : T ⊆ active (D.pt 3).val :=
    insert_subset (D.first 3) ((erase_subset _ _).trans (D.mem _))
  have h0 : T ⊆ active (D.out F k 0).val :=
    insert_subset (he ▸ D.entered F hk 0) (D.out_preserves F hk _)
  refine F.hit_eight (D.face_size hk 3) h D.ring_size
    (insert_subset (D.ring_mem.mpr (Or.inr ⟨3,rfl⟩))
      ((erase_subset _ _).trans (subset_union_left))) ?_ (insert_subset hd hx)
  intro i hi
  rcases D.ring_mem.mp hi with hi|⟨r,rfl⟩
  · exact ⟨_,D.mem _ hi,h2⟩
  fin_cases r
  · exact ⟨_,D.out_first F hk 0,h0⟩
  · exact ⟨_,D.out_second F hk 0,h0⟩
  · exact ⟨_,D.first 2,h2⟩
  · exact ⟨_,D.first 3,h3⟩
  exact ⟨_,D.second 3,h3⟩

theorem no_mid_ear (hk : k ∈ S) (he : D.tip F k 0 = D.d 3) :
    D.out F k 2 ≠ D.out F k 3 := by
  intro h
  have ht : D.tip F k 2 = D.d 4 := (D.ear_iff F hk 2).mp h
  have h1 : active (D.pt 2).val = insert (D.d 2) (insert k (insert (D.d 3) (S.erase k))) := by
    rw [D.side_active hk 2,insert_comm k]
    rfl
  have h2 : active (D.pt 3).val = insert k (insert (D.d 4) (insert (D.d 3) (S.erase k))) := by
    rw [D.side_active hk 3,insert_comm (D.d 3)]
    rfl
  have h3 : active (D.out F k 2).val =
      insert (D.d 4) (insert (D.d 2) (insert (D.d 3) (S.erase k))) := by
    rw [D.out_act F hk 2,ht]
    rfl
  rcases F.triangle_cover (D.face_size hk 3) h1 h2 h3 (D.off_other k (by decide))
      (D.off_inc hk _) (D.off_other k (by decide)) (fun e => D.off _ (e.symm ▸ hk))
      (D.injective.ne (by decide)) (fun e => D.off _ (e ▸ hk))
      (insert_subset (he ▸ D.entered F hk 0) (D.out_preserves F hk 0)) with e|e|e
  · exact D.out_interior F hk _ _ e
  · exact D.out_interior F hk _ _ e
  have hm := D.out_first F hk 0
  rw [e,D.out_has F hk,ht,D.injective.eq_iff] at hm
  exact (by decide : ¬ ((0:Fin 5) = 4 ∨ 0 = (2:Fin 5) ∨ (0:Fin 5) = 2+1)) hm

theorem opposite_tips (h : Short W b) (hk : k ∈ S) (he : D.tip F k 0 = D.d 3) :
    (D.tip F k 2 = D.d 1 ∧ D.tip F k 3 = D.d 0) ∨
    (D.tip F k 2 = D.d 0 ∧ D.tip F k 3 = D.d 1) := by
  have h2 : D.tip F k 2 = D.d 0 ∨ D.tip F k 2 = D.d 1 := by
    have hm := D.opposite_cover F h hk he (D.out_preserves F hk 2)
      (D.out_second F hk 2) (D.entered F hk 2)
    obtain ⟨r,hr⟩ := (D.ring_mem.mp hm).resolve_left (D.tip_off F hk _)
    fin_cases r
    · exact Or.inl hr.symm
    · exact Or.inr hr.symm
    · exact ((D.tip_fresh F hk 2).1 hr.symm).elim
    · exact ((D.tip_fresh F hk 2).2 hr.symm).elim
    exact (D.no_mid_ear F hk he ((D.ear_iff F hk 2).mpr hr.symm)).elim
  have h3 : D.tip F k 3 = D.d 0 ∨ D.tip F k 3 = D.d 1 := by
    have hm := D.opposite_cover F h hk he (D.out_preserves F hk 3)
      (D.out_first F hk 3) (D.entered F hk 3)
    obtain ⟨r,hr⟩ := (D.ring_mem.mp hm).resolve_left (D.tip_off F hk _)
    fin_cases r
    · exact Or.inl hr.symm
    · exact Or.inr hr.symm
    · exact (D.no_mid_ear F hk he ((D.mem_starts F).mp
        ((D.back_tip F hk 2).mp hr.symm))).elim
    · exact ((D.tip_fresh F hk 3).1 hr.symm).elim
    exact ((D.tip_fresh F hk 3).2 hr.symm).elim
  have hn (r : Fin 5) (hr : r = 0 ∨ r = 1)
      (t2 : D.tip F k 2 = D.d r) (t3 : D.tip F k 3 = D.d r) : False := by
    have hsize : (insert (D.d r) (insert (D.d 3) (S.erase k))).card = 4 := by
      have hr3 : r ≠ 3 := by rcases hr with rfl|rfl <;> decide
      rw [card_insert_of_notMem (D.off_other k hr3),D.face_size hk 3]
    have hr0 : D.d r ∈ active (D.out F k 0).val := by
      rcases hr with rfl|rfl
      · exact D.out_first F hk 0
      exact D.out_second F hk 0
    rcases F.third_vertex hsize
        (insert_subset (t2 ▸ D.entered F hk 2)
          (insert_subset (D.out_second F hk 2) (D.out_preserves F hk 2)))
        (insert_subset (t3 ▸ D.entered F hk 3)
          (insert_subset (D.out_first F hk 3) (D.out_preserves F hk 3)))
        (insert_subset hr0 (insert_subset (he ▸ D.entered F hk 0) (D.out_preserves F hk 0)))
        (D.no_mid_ear F hk he) with e|e
    · have hm := D.out_first F hk 2
      rw [← e,D.out_has F hk,he,D.injective.eq_iff] at hm
      exact (by decide : ¬ ((2:Fin 5) = 3 ∨ 2 = (0:Fin 5) ∨ (2:Fin 5) = 0+1)) hm
    have hm := D.out_second F hk 3
    rw [← e,D.out_has F hk,he,D.injective.eq_iff] at hm
    exact (by decide : ¬ ((3:Fin 5)+1 = 3 ∨ 3+1 = (0:Fin 5) ∨ (3:Fin 5)+1 = 0+1)) hm
  rcases h2 with h2|h2
  · exact Or.inr ⟨h2,h3.resolve_left (hn _ (Or.inl rfl) h2)⟩
  exact Or.inl ⟨h2,h3.resolve_right (hn _ (Or.inr rfl) h2)⟩


end Belt
end RankCompetition.NR01.Odd.Slice
