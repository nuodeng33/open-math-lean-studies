module

public import RankCompetition.NR01.ShadowHexSide

/-!
# The two possible tip patterns of a transverse hexagon
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace Belt

variable {S : Finset I} (F : FiveSlice W b) (D : Belt W b S 6) {u k : I}

include F in
theorem no_third (hk : k ∈ S) {r t : Fin 6} (hrt : r ≠ t)
    {x y z : Points W b} (hx : S.erase k ⊆ active x.val)
    (hy : S.erase k ⊆ active y.val) (hz : S.erase k ⊆ active z.val)
    (hxr : D.d r ∈ active x.val) (hxt : D.d t ∈ active x.val)
    (hyr : D.d r ∈ active y.val) (hyt : D.d t ∈ active y.val)
    (hzr : D.d r ∈ active z.val) (hzt : D.d t ∈ active z.val)
    (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) : False := by
  have hs : (insert (D.d r) (insert (D.d t) (S.erase k))).card = 4 := by
    rw [card_insert_of_notMem (D.off_other k hrt),D.face_size hk t]
  exact (F.third_vertex hs (insert_subset hxr (insert_subset hxt hx))
    (insert_subset hyr (insert_subset hyt hy)) (insert_subset hzr (insert_subset hzt hz))
    hxy).elim hzx hzy

structure Plus (k u : I) : Prop extends D.Initial F k u where
  two : D.tip F k 2 = D.d 5
  five : D.tip F k 5 = D.d 2

theorem classified (h : D.Initial F k u) (hi : F.Isolated) :
    D.Plus F k u ∨ D.flip.Plus F k u := by
  have hk := h.member
  have he := D.ear_three F h hi
  have h2 : D.tip F k 2 = D.d 5 ∨ D.tip F k 2 = D.d 0 :=
    D.far_six F h hi (r := 2) (by rw [ears,he]; decide) (by decide)
  have h5 : D.tip F k 5 = D.d 2 ∨ D.tip F k 5 = D.d 3 :=
    D.far_six F h hi (r := 5) (by rw [ears,he]; decide) (by decide)
  have neq (r t : Fin 6) (hr : r ≠ 3) (ht : t ≠ 3) (hne : r ≠ t) :
      D.out F k r ≠ D.out F k t := by
    apply mt (D.out_injective F hk ?_ ?_) hne
    · rw [Ne,← D.mem_starts F,he]
      exact fun h' => hr (mem_singleton.mp h')
    rw [Ne,← D.mem_starts F,he]
    exact fun h' => ht (mem_singleton.mp h')
  have h25 := neq 2 5 (by decide) (by decide) (by decide)
  rcases h2 with h2|h2 <;> rcases h5 with h5|h5
  · exact Or.inl ⟨h,h2,h5⟩
  · have h34 := (D.mem_starts F).mp (show 3 ∈ D.starts F k by rw [he]; simp)
    have h43 : D.d 3 ∈ active (D.out F k 4).val := h34 ▸ D.out_first F hk 3
    exact (D.no_third F hk (r := 3) (t := 5) (by decide)
      (D.out_preserves F hk 2) (D.out_preserves F hk 5) (D.out_preserves F hk 4)
      (D.out_second F hk 2) (h2 ▸ D.entered F hk 2) (h5 ▸ D.entered F hk 5)
      (D.out_first F hk 5) h43 (D.out_second F hk 4) h25
      (neq _ _ (by decide) (by decide) (by decide))
      (neq _ _ (by decide) (by decide) (by decide))).elim
  · obtain ⟨o,ho,e⟩ := D.remaining F h hi
    have hn (r : Fin 6) : o ≠ D.out F k r := fun e' => (mem_sdiff.mp ho).2
      (mem_union_right _ (mem_image.mpr ⟨r,mem_univ _,e'.symm⟩))
    exact (D.no_third F hk (r := 0) (t := 2) (by decide)
      (D.out_preserves F hk 2) (D.out_preserves F hk 5) (FiveSlice.mem_onFace.mp (mem_sdiff.mp ho).1)
      (h2 ▸ D.entered F hk 2) (D.out_first F hk 2) (D.out_second F hk 5)
      (h5 ▸ D.entered F hk 5) (by rw [e]; simp only [mem_insert]; tauto)
      (by rw [e]; simp only [mem_insert]; tauto) h25 (hn _) (hn _)).elim
  · exact Or.inr ⟨D.flip_initial F h,h5,h2⟩

include D in
theorem normalized (hi : F.Isolated) (hk : k ∈ S) :
    ∃ E : Belt W b S 6, ∃ u, E.Plus F k u := by
  obtain ⟨u,hu⟩ := D.spare_exists F
  obtain ⟨s,hs,ht⟩ := D.rotate_extras F hi hk hu
  rcases (D.rotate s).classified F ⟨hk,D.rotate_spare s hu,hs,ht⟩ hi with e|e
  · exact ⟨_,u,e⟩
  exact ⟨_,u,e⟩


end Belt
end RankCompetition.NR01.Odd.Slice
