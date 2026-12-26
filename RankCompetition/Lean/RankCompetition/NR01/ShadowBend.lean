module

public import RankCompetition.NR01.ShadowWarpSide

/-!
# Square and pentagonal corners in a short shadow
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


variable {k l : I} {S : Finset I}

abbrev turn (x : Points W b) (i j : I) := F.add (F.next x i) j

def Free (x : Points W b) : Prop :=
  Set.InjOn (F.add x) (↑(active x.val) : Set I)

/-- A corner where dropping one label changes the entering label for the other. -/
structure Bent (x : Points W b) (i j : I) : Prop where
  left : i ∈ active x.val
  right : j ∈ active x.val
  diff : i ≠ j
  turn_ne : F.turn x i j ≠ F.add x j

theorem add_fresh (hi : i ∈ active x.val) (hj : j ∈ active x.val) :
    F.add x i ≠ j := fun e => F.enters hi (e.symm ▸ hj)

theorem onto_inactive (hx : F.Free x) (hi : i ∉ active x.val) :
    ∃ k ∈ active x.val, F.add x k = i := by
  have he : (active x.val).image (F.add x) = (active x.val)ᶜ := by
    apply eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hr
      exact mem_compl.mpr (F.enters hs)
    rw [card_image_of_injOn hx,card_compl,F.labels,F.full.card]
  exact mem_image.mp (show i ∈ (active x.val).image (F.add x) by rw [he]; exact mem_compl.mpr hi)

theorem turn_at_square (hi : i ∈ active x.val) (hj : j ∈ active x.val) (hne : i ≠ j)
    (he : F.turn x i j = F.add x j) :
    F.next (F.next x i) j = F.next (F.next x j) i ∧ F.turn x j i = F.add x i := by
  have hj' := F.keeps hi hj hne.symm
  have hi' := F.keeps hj hi hne
  have hna : F.add x j ≠ i := F.add_fresh hj hi
  have hnb : F.add x i ≠ j := F.add_fresh hi hj
  have hd : F.add x j ≠ F.add x i := fun e =>
    F.enters hj' (show F.turn x i j ∈ active (F.next x i).val by
      rw [he,e]; exact (F.star x).adds i hi)
  have h' : F.next (F.next x j) i = F.next (F.next x i) j := by
    apply F.unique hi'
    · exact F.off_next hj' (F.omits hi) (fun e => hna (he.symm.trans e.symm))
    intro t ht hn
    rw [F.exchange hj] at ht
    rcases mem_insert.mp ht with rfl|h
    · rw [← he]
      exact (F.star _).adds _ hj'
    exact F.keeps hj' (F.keeps hi (mem_erase.mp h).2 hn) (mem_erase.mp h).1
  refine ⟨h'.symm,F.add_of_new hi' (F.off_next hj (F.enters hi) hd.symm) ?_⟩
  rw [h']
  exact F.keeps hj' ((F.star x).adds _ hi) hnb

theorem turned (hi : i ∈ active x.val) (hj : j ∈ active x.val)
    (hne : i ≠ j) (hn : ¬ F.Bent x i j) : F.turn x i j = F.add x j :=
  Classical.byContradiction fun e => hn ⟨hi,hj,hne,e⟩

theorem bent_flip (h : F.Bent x i j) : F.Bent x j i :=
  ⟨h.right,h.left,h.diff.symm,fun e => h.turn_ne
    (F.turn_at_square h.right h.left h.diff.symm e).2⟩

include F in
theorem corner_data (hi : i ∈ active x.val) (hj : j ∈ active x.val) (hne : i ≠ j) :
    ∃ S : Finset I, S.card = 3 ∧ i ∉ S ∧ j ∉ S ∧ active x.val = insert i (insert j S) := by
  let T := ((active x.val).erase i).erase j
  have hj' : j ∈ (active x.val).erase i := mem_erase.mpr ⟨hne.symm,hj⟩
  have he : T.card = 3 := by
    have := card_erase_add_one hi
    have := card_erase_add_one hj'
    have := F.full.card x
    unfold T
    omega
  exact ⟨T,he,fun e => notMem_erase _ _ (mem_erase.mp e).2,notMem_erase _ _,
    by unfold T; rw [insert_erase hj',insert_erase hi]⟩

theorem bent_belt (hs : Short W b) (h : F.Bent x i j) (ha : F.add x i ≠ F.add x j) :
    ∃ T : Finset I, ∃ D : Belt W b T 5, D.pt 0 = x ∧ D.d 0 = i ∧ D.d 1 = j := by
  obtain ⟨T,ht,hi,hj,e⟩ := F.corner_data h.left h.right h.diff
  obtain ⟨m,hm,D,rfl,rfl,rfl⟩ := F.belt ht e hi hj h.diff
  have hl := D.lo
  have hu := hs ht
  rw [D.count F] at hu
  rcases show m = 3 ∨ m = 4 ∨ m = 5 by omega with rfl|rfl|rfl
  · exact (ha ((D.side_label F 0).trans (D.tip_before F 0).symm)).elim
  · have e' : F.next (D.pt 0) (D.d 0) = D.pt 1 := D.advance F 0
    apply h.turn_ne.elim
    unfold turn
    rw [e']
    exact (D.side_label F 1).trans (D.tip_before F 0).symm
  exact ⟨_,D,rfl,rfl,rfl⟩

theorem bent_turn (hs : Short W b) (h : F.Bent x i j) (ha : F.add x i ≠ F.add x j) :
    F.turn x i j = F.turn x j i := by
  obtain ⟨T,D,rfl,rfl,rfl⟩ := F.bent_belt hs h ha
  have e : F.next (D.pt 0) (D.d 0) = D.pt 1 := D.advance F 0
  have e' : F.next (D.pt 0) (D.d 1) = D.pt 4 := D.retreat F 0
  unfold turn
  rw [e,e']
  exact (D.side_label F 1).trans (D.tip_before F 4).symm

theorem fork_rebase (h : F.Fork x i j) :
    F.Fork (F.next x i) (F.add x i) j := by
  refine ⟨(F.star _).adds _ h.left,F.keeps h.left h.right h.diff.symm,
    F.add_fresh h.left h.right,?_⟩
  rw [F.back_add h.left]
  symm
  apply F.add_of_new (F.keeps h.left h.right h.diff.symm) (F.omits h.left)
  rw [h.next]
  exact F.keeps h.right h.left h.diff


end FiveSlice

end RankCompetition.NR01.Odd.Slice
