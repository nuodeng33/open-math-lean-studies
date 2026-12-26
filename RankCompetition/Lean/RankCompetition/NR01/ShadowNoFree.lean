module

public import RankCompetition.NR01.ShadowBoxSide

/-!
# At least five labels occur on any three-face with triangular sections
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


variable {k l m : I} {S : Finset I}

theorem keep_count (hi : F.Isolated) (hs : S.card = 2) (x : Points W b) :
    2 ≤ ((active x.val \ S).image (F.add x)).card := by
  have he := F.four_entries hi x
  have hu : (active x.val).image (F.add x) ⊆
      (active x.val \ S).image (F.add x) ∪ S.image (F.add x) := by
    intro a ha
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
    by_cases h : r ∈ S
    · exact mem_union_right _ (mem_image.mpr ⟨r,h,rfl⟩)
    exact mem_union_left _ (mem_image.mpr ⟨r,mem_sdiff.mpr ⟨hr,h⟩,rfl⟩)
  have hle := (he.trans (card_le_card hu)).trans (card_union_le _ _)
  have h' : (S.image (F.add x)).card ≤ 2 := card_image_le.trans hs.le
  omega

theorem missing_face (hx : S ⊆ active x.val) {T : Finset I}
    (ht : ∀ z : Points W b, S ⊆ active z.val → ∀ r ∈ T, r ∉ active z.val) :
    ((active x.val \ S).image (F.add x)).card + T.card ≤ 5 := by
  have hn : Disjoint ((active x.val \ S).image (F.add x)) T := by
    refine disjoint_left.mpr ?_
    intro r hr hrt
    obtain ⟨s,hs',rfl⟩ := mem_image.mp hr
    obtain ⟨hm,hns⟩ := mem_sdiff.mp hs'
    have h' : S ⊆ active (F.next x s).val :=
      fun _ hl => F.keeps hm (hx hl) (fun e => hns (e ▸ hl))
    exact ht _ h' _ hrt ((F.star _).adds _ hm)
  have hsub : (active x.val \ S).image (F.add x) ∪ T ⊆ (active x.val)ᶜ := by
    intro r hr
    apply mem_compl.mpr
    rcases mem_union.mp hr with hr|hr
    · obtain ⟨s,hs',rfl⟩ := mem_image.mp hr
      exact F.enters (mem_sdiff.mp hs').1
    exact ht _ hx _ hr
  rw [← card_union_of_disjoint hn]
  exact (card_le_card hsub).trans (by rw [card_compl,F.labels,F.full.card])

theorem small_face (hi : F.Isolated) (hs : S.card = 2) {T : Finset I}
    (ht : ∀ z : Points W b, S ⊆ active z.val → ∀ r ∈ T, r ∉ active z.val) :
    T.card ≤ 3 := by
  obtain ⟨z,hz⟩ := F.full.cover S hs.le
  have := F.keep_count hi hs z
  have := F.missing_face hz ht
  omega

theorem small_fork (hi : F.Isolated) (h : F.Fork x i j) {T : Finset I}
    (ht : ∀ z : Points W b, i ∈ active z.val → j ∈ active z.val → ∀ r ∈ T, r ∉ active z.val) :
    T.card ≤ 2 := by
  let S := ({i,j} : Finset I)
  have hs : S.card = 2 := card_eq_two.mpr ⟨_,_,h.diff,rfl⟩
  have hx : S ⊆ active x.val := insert_subset h.left (singleton_subset_iff.mpr h.right)
  have inj : Set.InjOn (F.add x) (↑(active x.val \ S) : Set I) := by
    intro a ha c hc e
    by_contra hn
    obtain ⟨ha',ha''⟩ := mem_sdiff.mp ha
    exact ha'' (mem_insert.mpr ((hi _ _ h.left _ h.right h.diff h.common _
      ha' _ (mem_sdiff.mp hc).1 hn e).imp_right mem_singleton.mpr))
  have hle := F.missing_face hx (T := T)
    (fun z hz => ht z (hz (by simp [S])) (hz (by simp [S])))
  rw [card_image_of_injOn inj,card_sdiff_of_subset hx,F.full.card,hs] at hle
  omega

theorem box_common (hs : Short W b) (hi : F.Isolated) (h : F.Box x i j k l m)
    (hb : F.FarTip x k l i)
    (z : Points W b) (hj : j ∈ active z.val) (ha : F.add x j ∈ active z.val)
    (r : I) (hr : r ∈ ({k,l,m} : Finset I)) : r ∉ active z.val := by
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl
  · exact fun e => F.box_side hs hi h hj e ha
  · exact fun e => F.box_side hs hi (F.box_right h) hj e ha
  intro hm
  apply F.far_misses hs hi hb h.grid.a.right h.grid.jk h.grid.jl h.grid.a.diff.symm
      (z := z) ?_ ha
  intro t ht htk htl hti
  rw [F.box_list h] at ht
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact (hti rfl).elim
  · exact hj
  · exact (htk rfl).elim
  · exact (htl rfl).elim
  exact hm

theorem no_transverse (hs : Short W b) (hi : F.Isolated) (h : F.Box x i j k l m)
    (hb : F.FarTip x k l i) (hc : F.FarTip (F.next x m) k l i) : False := by
  let S := ({j,F.add x j} : Finset I)
  let T := insert (F.add x m) ({k,l,m} : Finset I)
  have hs' : S.card = 2 :=
    card_eq_two.mpr ⟨_,_,(F.add_fresh h.grid.a.right h.grid.a.right).symm,rfl⟩
  have ht' : T.card = 4 := by
    unfold T
    rw [card_insert_of_notMem (by simp [F.add_fresh h.far.other h.grid.b.left,
      F.add_fresh h.far.other h.grid.b.right,F.add_fresh h.far.other h.far.other]),
      card_insert_of_notMem (by simp [h.grid.b.diff,h.m_k.symm]),
      card_insert_of_notMem (by simp [h.ml.symm]),card_singleton]
  have H := F.box_next hs hi h
  have e : F.add (F.next x m) j = F.add x j := (F.box_flat hs hi h).stable _ h.grid.a.right h.far.kj.symm
  have ht : ∀ z : Points W b, S ⊆ active z.val → ∀ r ∈ T, r ∉ active z.val := by
    intro z hz r hr
    have hj : j ∈ active z.val := hz (by simp [S])
    have ha : F.add x j ∈ active z.val := hz (by simp [S])
    rcases mem_insert.mp hr with rfl|hr
    · exact F.box_common hs hi H hc z hj (e.symm ▸ ha) _ (by simp)
    exact F.box_common hs hi h hb z hj ha _ hr
  have := F.small_face hi hs' ht
  omega

theorem no_alternating (hs : Short W b) (hi : F.Isolated) (h : F.Box x i j k l m)
    (hb : F.FarTip x k l i) (hc : F.FarTip (F.next x m) k l j) : False := by
  have p := F.fork_rebase (F.far_fork hs hc)
  change F.Fork _ (F.turn (F.next x m) k l) j at p
  rw [hc.via] at p
  have e : F.add (F.next x m) j = F.add x j :=
    (F.box_flat hs hi h).stable _ h.grid.a.right h.far.kj.symm
  rw [e] at p
  have ht := F.small_fork hi p.swap (F.box_common hs hi h hb)
  rw [card_insert_of_notMem (by simp [h.grid.b.diff,h.m_k.symm]),
    card_insert_of_notMem (by simp [h.ml.symm]),card_singleton] at ht
  omega

variable {n : ℕ} (M : Picture n W b) (C : Wheel W b)

include M C in
theorem no_box (hs : Short W b) (h : F.Box x i j k l m) (hb : F.FarTip x k l i) : False := by
  have hi := F.isolated M C
  rcases F.box_other M C hs (F.box_next hs hi h) with hc|hc
  · exact F.no_transverse hs hi h hb hc
  exact F.no_alternating hs hi h hb hc

include M C in
theorem no_free (x : Points W b) : ¬ F.Free x := by
  intro hx
  have hs : Short W b := fun {_} => F.polygon_five M C
  obtain ⟨i,j,k,l,m,h⟩ := F.box_exists hs (F.isolated M C) hx
  rcases F.box_other M C hs h with hb|hb
  · exact F.no_box M C hs h hb
  exact F.no_box M C hs (F.box_left hs h) hb

include M C in
theorem fork_at (x : Points W b) : ∃ i j, F.Fork x i j := by
  have h := F.no_free M C x
  unfold Free Set.InjOn at h
  push Not at h
  obtain ⟨i,hi,j,hj,e,hn⟩ := h
  exact ⟨i,j,hi,hj,hn,e⟩


end FiveSlice

end RankCompetition.NR01.Odd.Slice
