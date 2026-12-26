module

public import RankCompetition.NR01.ShadowHexMove

/-!
# The remaining vertex above a hexagon with two fixed extra tips
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace Belt

variable {S : Finset I} {m : ℕ} [NeZero m]
  (C : Belt W b S m) (F : FiveSlice W b) {k u : I}

theorem entered (hk : k ∈ S) (r : Fin m) :
    C.tip F k r ∈ active (C.out F k r).val := (F.star _).adds _ (C.mem r hk)

theorem back_tip (hk : k ∈ S) (r : Fin m) :
    C.tip F k (r+1) = C.d r ↔ r ∈ C.starts F k := by
  constructor
  · intro h
    apply (C.mem_starts F).mpr
    apply F.unique (C.mem r hk) (F.omits (C.mem (r+1) hk))
    intro l hl hn
    rw [C.act] at hl
    rcases mem_insert.mp hl with rfl|h'
    · rw [← h]
      exact C.entered F hk _
    rcases mem_insert.mp h' with rfl|hs
    · exact C.out_first F hk _
    exact C.out_preserves F hk _ (mem_erase.mpr ⟨hn,hs⟩)
  intro he
  have hb := C.ear_back F hk _ ((C.mem_starts F).mp he)
  rw [C.tip_before F (r+1),add_sub_cancel_right] at hb
  exact hb

theorem tip_fresh (hk : k ∈ S) (r : Fin m) :
    C.tip F k r ≠ C.d r ∧ C.tip F k r ≠ C.d (r+1) := by
  have h : C.tip F k r ∉ active (C.pt r).val := F.enters (C.mem r hk)
  exact ⟨fun e => h (e.symm ▸ C.first r),fun e => h (e.symm ▸ C.second r)⟩

theorem out_interior (hk : k ∈ S) (r s : Fin m) : C.out F k r ≠ C.pt s :=
  fun e => F.omits (C.mem r hk) (by rw [show F.next (C.pt r) k = _ from e]; exact C.mem _ hk)

variable (D : Belt W b S 6)

include F in
theorem all_labels (hu : D.spare u) (r : I) :
    r ∈ S ∨ r = u ∨ ∃ s, r = D.d s := by
  have hcard : (insert u (univ.image D.d)).card = 7 := by
    have hn : u ∉ univ.image D.d := by
      intro he
      obtain ⟨t,_,ht⟩ := mem_image.mp he
      exact hu.2 t ht
    rw [card_insert_of_notMem hn,card_image_of_injective _ D.injective,card_univ,Fintype.card_fin]
  have he : insert u (univ.image D.d) = Sᶜ := by
    apply eq_of_subset_of_card_le
    · apply insert_subset (mem_compl.mpr hu.1)
      intro t ht
      obtain ⟨s,_,rfl⟩ := mem_image.mp ht
      exact mem_compl.mpr (D.off _)
    rw [hcard,card_compl,F.labels,D.size]
  by_cases hr : r ∈ S
  · exact Or.inl hr
  have hs : r ∈ insert u (univ.image D.d) := by rw [he]; exact mem_compl.mpr hr
  rcases mem_insert.mp hs with e|e
  · exact Or.inr (Or.inl e)
  obtain ⟨s,_,h⟩ := mem_image.mp e
  exact Or.inr (Or.inr ⟨s,h.symm⟩)

structure Initial (k u : I) : Prop where
  member : k ∈ S
  spare : D.spare u
  zero : D.tip F k 0 = u
  one : D.tip F k 1 = u

theorem coordinate (h : D.Initial F k u) (hi : F.Isolated) :
    D.extra F k u = {0,1} := by
  symm
  refine eq_of_subset_of_card_le ?_ ?_
  · exact insert_subset (mem_filter.mpr ⟨mem_univ _,h.zero⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,h.one⟩))
  rw [(D.six_data F hi h.member h.spare).2.1]
  decide

theorem remaining (h : D.Initial F k u) (hi : F.Isolated) :
    ∃ o ∈ D.rest F k, active o.val =
      insert u (insert (D.d 0) (insert (D.d 2) (S.erase k))) := by
  let w := D.out F k
  have he := D.coordinate F h hi
  have hw (r : Fin 6) (hr : r ∈ ({0,1} : Finset (Fin 6))) :
      ∃ x ∈ D.rest F k, active (w r).val \ {D.d 1} ⊆ active x.val := by
    have hrex : r ∈ D.extra F k u := by rw [he]; exact hr
    have hd : D.d 1 ∈ active (w r).val := by
      rcases mem_insert.mp hr with rfl|hr
      · exact D.out_second F h.member 0
      obtain rfl := mem_singleton.mp hr
      exact D.out_first F h.member 1
    let x := F.next (w r) (D.d 1)
    have hs : active (w r).val \ {D.d 1} ⊆ active x.val := by
      intro t ht
      obtain ⟨hm,hn⟩ := mem_sdiff.mp ht
      exact F.keeps hd hm (fun e => hn (mem_singleton.mpr e))
    have hu : u ∈ active x.val := hs (mem_sdiff.mpr ⟨D.extra_label F h.member hrex,
      fun e => h.spare.2 _ (mem_singleton.mp e).symm⟩)
    have ha : S.erase k ⊆ active x.val :=
      fun _ hl => hs (mem_sdiff.mpr ⟨D.out_preserves F h.member r hl,
        fun e => D.off _ ((mem_singleton.mp e) ▸ (mem_erase.mp hl).2)⟩)
    have hh := D.extra_cover F h.member h.spare (FiveSlice.mem_onFace.mpr (insert_subset hu ha))
    refine ⟨x,?_,hs⟩
    rcases mem_union.mp hh with hh|hh
    · exact hh
    obtain ⟨t,ht,eq⟩ := mem_image.mp hh
    rw [he] at ht
    apply False.elim
    apply F.omits hd
    change D.d 1 ∈ active x.val
    rw [← eq]
    rcases mem_insert.mp ht with rfl|ht
    · exact D.out_second F h.member 0
    obtain rfl := mem_singleton.mp ht
    exact D.out_first F h.member 1
  obtain ⟨o,ho,h0⟩ := hw 0 (by simp)
  obtain ⟨v,hv,h1⟩ := hw 1 (by simp)
  have eq := card_le_one.mp (D.six_data F hi h.member h.spare).2.2.2.le _ hv _ ho
  subst v
  refine ⟨o,ho,?_⟩
  have hs0 := h0 (show u ∈ active (w 0).val \ {D.d 1} from mem_sdiff.mpr
    ⟨D.extra_label F h.member (by rw [he]; simp),fun e => h.spare.2 _ (mem_singleton.mp e).symm⟩)
  have hs1 := h0 (show D.d 0 ∈ active (w 0).val \ {D.d 1} from mem_sdiff.mpr
    ⟨D.out_first F h.member _,fun e => (by decide : (0:Fin 6) ≠ 1) (D.injective (mem_singleton.mp e))⟩)
  have hs2 := h1 (show D.d 2 ∈ active (w 1).val \ {D.d 1} from mem_sdiff.mpr
    ⟨D.out_second F h.member 1,fun e => (by decide : (2:Fin 6) ≠ 1) (D.injective (mem_singleton.mp e))⟩)
  symm
  apply eq_of_subset_of_card_le (insert_subset hs0 (insert_subset hs1 (insert_subset hs2
    (FiveSlice.mem_onFace.mp (mem_sdiff.mp ho).1))))
  have hu : u ∉ insert (D.d 0) (insert (D.d 2) (S.erase k)) := by
    simp [h.spare.1,(h.spare.2 0).symm,(h.spare.2 2).symm]
  have hd : D.d 0 ∉ insert (D.d 2) (S.erase k) := by
    simp [D.off 0,D.injective.eq_iff]
  rw [F.full.card,card_insert_of_notMem hu,card_insert_of_notMem hd,
    card_insert_of_notMem (fun h => D.off 2 (mem_erase.mp h).2),
    card_erase_add_one h.member,D.size]

end Belt
end RankCompetition.NR01.Odd.Slice
