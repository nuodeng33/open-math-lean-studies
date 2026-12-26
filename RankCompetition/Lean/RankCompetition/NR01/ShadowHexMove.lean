module

public import RankCompetition.NR01.ShadowEars

/-!
# The two extra tips of a hexagon are consecutive
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace FiveSlice

variable (F : FiveSlice W b) {x y : Points W b} {i j : I}

variable {S : Finset I}

include F in
theorem lower_data (hx : S ⊆ active x.val) (hs : S.card = 3) :
    ∃ i j, i ∉ S ∧ j ∉ S ∧ i ≠ j ∧ active x.val = insert i (insert j S) := by
  have he : (active x.val \ S).card = 2 := by rw [card_sdiff_of_subset hx,F.full.card,hs]
  obtain ⟨a,d,hne,h⟩ := card_eq_two.mp he
  obtain ⟨ha,hna⟩ := mem_sdiff.mp (show a ∈ active x.val \ S by rw [h]; simp)
  obtain ⟨hd,hnd⟩ := mem_sdiff.mp (show d ∈ active x.val \ S by rw [h]; simp)
  refine ⟨a,d,hna,hnd,hne,?_⟩
  symm
  apply eq_of_subset_of_card_le (insert_subset ha (insert_subset hd hx))
  rw [card_insert_of_notMem (by simp [hne,hna] : a ∉ insert d S),
    card_insert_of_notMem hnd,F.full.card,hs]

theorem polygon_bound (hi : F.Isolated) (hs : S.card = 3) :
    (onFace W b S).card ≤ 6 := by
  by_cases h : (onFace W b S).Nonempty
  · obtain ⟨v,hv⟩ := h
    obtain ⟨a,d,ha,hd,ne,e⟩ := F.lower_data (mem_onFace.mp hv) hs
    obtain ⟨m,hm,C,_⟩ := F.belt hs e ha hd ne
    rw [C.count F]
    exact C.six_or_less F hi
  exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)).le.trans (Nat.zero_le _)

include F in
theorem joined (hs : S.card = 3) (hc : (onFace W b S).card = 3)
    (hx : S ⊆ active x.val) (hy : S ⊆ active y.val) (hne : x ≠ y) :
    Linked x y := by
  obtain ⟨a,d,ha,hd,nad,e⟩ := F.lower_data hx hs
  have hA : a ∈ active x.val := by rw [e]; exact mem_insert_self _ _
  have hD : d ∈ active x.val := by rw [e]; exact mem_insert_of_mem (mem_insert_self _ _)
  have hnext (l : I) (hl : l ∈ active x.val) (hn : l ∉ S) :
      F.next x l ∈ onFace W b S :=
    mem_onFace.mpr fun _ hs' => F.keeps hl (hx hs') (fun e' => hn (e' ▸ hs'))
  have hall : ({x,F.next x a,F.next x d} : Finset (Points W b)) = onFace W b S := by
    apply eq_of_subset_of_card_le (insert_subset (mem_onFace.mpr hx)
      (insert_subset (hnext a hA ha) (singleton_subset_iff.mpr (hnext d hD hd))))
    rw [hc]
    exact (card_eq_three.mpr ⟨_,_,_,(F.linked hA).ne,(F.linked hD).ne,
      fun hh => nad (F.next_inj x hA hD hh),rfl⟩).ge
  have hy' := mem_onFace.mpr hy
  rw [← hall,mem_insert,mem_insert,mem_singleton] at hy'
  rcases hy'.resolve_left hne.symm with rfl|rfl
  · exact F.linked hA
  exact F.linked hD

end FiveSlice

namespace Belt
variable {S : Finset I} {m : ℕ} [NeZero m]
  (C : Belt W b S m) (F : FiveSlice W b) {u k : I}

def rotate (t : Fin m) : Belt W b S m where
  d := fun i => C.d (t+i)
  pt := fun i => C.pt (t+i)
  lo := C.lo
  hi := C.hi
  size := C.size
  injective := fun _ _ e => add_left_cancel (C.injective e)
  off := fun _ => C.off _
  act := fun i => by rw [C.act,add_assoc]

@[simp] theorem rotate_tip (t r : Fin m) :
    (C.rotate t).tip F k r = C.tip F k (t+r) := rfl

theorem rotate_spare (t : Fin m) (h : C.spare u) : (C.rotate t).spare u :=
  ⟨h.1,fun _ => h.2 _⟩

theorem out_has (hk : k ∈ S) (s t : Fin m) :
    C.d t ∈ active (C.out F k s).val ↔
      C.d t = C.tip F k s ∨ t = s ∨ t = s+1 := by
  rw [C.out_act F hk]
  have h : C.d t ∉ S.erase k := fun e => C.off _ (mem_erase.mp e).2
  simp only [mem_insert,h,C.injective.eq_iff,or_false]

theorem not_at_extra (hk : k ∈ S) (hu : C.spare u) {s : Fin m}
    (hs : s ∈ C.extra F k u) (t : Fin m) :
    C.d t ∈ active (C.out F k s).val ↔ t = s ∨ t = s+1 := by
  rw [C.out_has F hk,(mem_filter.mp hs).2,or_iff_right (hu.2 t)]

variable (D : Belt W b S 6)

include F in
theorem spare_exists : ∃ u, D.spare u := by
  have hc : (univ.image D.d).card = 6 := by
    rw [card_image_of_injective _ D.injective,card_univ,Fintype.card_fin]
  obtain ⟨u,hu,hn⟩ := exists_mem_notMem_of_card_lt_card
    (s := univ.image D.d) (t := Sᶜ) (by rw [hc,card_compl,F.labels,D.size]; decide)
  exact ⟨u,mem_compl.mp hu,fun t he => hn (mem_image.mpr ⟨t,mem_univ _,he⟩)⟩

theorem extras_join (hi : F.Isolated) (hk : k ∈ S) (hu : D.spare u) :
    ∃ r, D.extra F k u = {r,r+1} := by
  obtain ⟨_,he,_,hr⟩ := D.six_data F hi hk hu
  let X := insert u (S.erase k)
  have hX : X.card = 3 := by
    unfold X
    rw [card_insert_of_notMem (fun h => hu.1 (mem_erase.mp h).2)]
    exact (card_erase_add_one hk).trans D.size
  have hs (r : Fin 6) (hr' : r ∈ D.extra F k u) : X ⊆ active (D.out F k r).val :=
    insert_subset (D.extra_label F hk hr') (D.out_preserves F hk r)
  obtain ⟨a,c,hac,hac'⟩ := card_eq_two.mp he
  have ha : a ∈ D.extra F k u := by rw [hac']; simp
  have hc : c ∈ D.extra F k u := by rw [hac']; simp
  have hlow := (F.three_bound hX (hs _ ha)).1
  have hhigh := ((card_le_card (D.extra_cover F hk hu)).trans (card_union_le _ _)).trans
    (Nat.add_le_add le_rfl card_image_le)
  change (FiveSlice.onFace W b X).card ≤ _ at hhigh
  have hm : (FiveSlice.onFace W b X).card = 3 := by omega
  have hne : D.out F k a ≠ D.out F k c := by
    apply mt (D.out_injective F hk ?_ ?_) hac
    · intro h
      exact disjoint_left.mp (D.ear_extra F hk hu)
        (mem_union_left _ ((D.mem_starts F).mpr h)) ha
    intro h
    exact disjoint_left.mp (D.ear_extra F hk hu)
      (mem_union_left _ ((D.mem_starts F).mpr h)) hc
  obtain ⟨l,_,_,hret⟩ := F.joined hX hm (hs _ ha) (hs _ hc) hne
  by_cases h : D.d a = l
  · have hdl : D.d (a+1) ≠ l := by rw [← h]; exact (D.sep a).1.symm
    have hnext := (D.not_at_extra F hk hu hc (a+1)).mp (hret _ (D.out_second F hk a) hdl)
    have e := hnext.resolve_right (fun h' => hac (add_right_cancel h'))
    exact ⟨a,by rw [hac',e]⟩
  have hnext := (D.not_at_extra F hk hu hc a).mp (hret _ (D.out_first F hk a) h)
  exact ⟨c,by rw [hac',hnext.resolve_left hac]; ext; simp [or_comm]⟩

theorem rotate_extras (hi : F.Isolated) (hk : k ∈ S) (hu : D.spare u) :
    ∃ r, (D.rotate r).tip F k 0 = u ∧ (D.rotate r).tip F k 1 = u := by
  obtain ⟨r,hr⟩ := D.extras_join F hi hk hu
  refine ⟨r,?_,?_⟩
  · rw [D.rotate_tip,add_zero]
    exact (mem_filter.mp (show r ∈ D.extra F k u by rw [hr]; simp)).2
  rw [D.rotate_tip]
  exact (mem_filter.mp (show r+1 ∈ D.extra F k u by rw [hr]; simp)).2

end Belt
end RankCompetition.NR01.Odd.Slice
