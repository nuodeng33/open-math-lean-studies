module

public import RankCompetition.NR01.ShadowFar

/-!
# Transporting pentagons through a square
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


variable {k l : I}

theorem far_turn_ne (hs : Short W b) (hi : F.Isolated) (h : F.FarTip x i j k)
    (hl : l ∈ active x.val) (hli : l ≠ i) (hlj : l ≠ j) :
    F.turn (F.next x i) l j ≠ F.add x j := by
  by_cases he : l = k
  · subst l
    have h' := (F.far_fork hs h).swap
    have h1 : F.turn (F.next x i) k j = k :=
      (F.fork_rebase h').common.symm.trans (F.back_add h'.left)
    exact fun e => F.add_fresh h.right h.other (e.symm.trans h1)
  have ht := F.square_else hs hi h.free h.toBent hl hli.symm hlj
  have hne : F.add x k ≠ F.add x j := fun e => h.kj (h.free h.other h.right e)
  have hne' : F.turn x i l ≠ F.turn x i j := by
    rw [ht,h.via]
    exact fun e => he (h.free hl h.other e)
  intro et
  have hb : F.Bent (F.next x i) l j :=
    ⟨F.keeps h.left hl hli,F.keeps h.left h.right h.diff.symm,hlj,
      fun e => hne ((h.via.symm.trans e.symm).trans et)⟩
  have hd := (F.bent_turn hs hb hne').symm.trans et
  obtain ⟨T,D,hw,rfl,rfl,rfl⟩ := F.far_belt hs h
  have hact : active (D.pt 0).val = insert (D.d 0) (insert (D.d 1) T) := D.act 0
  rw [hact] at hl
  have hl' := (mem_insert.mp ((mem_insert.mp hl).resolve_left hli)).resolve_left hlj
  have h1 : F.next (D.pt 0) (D.d 0) = D.pt 1 := D.advance F 0
  have h2 : F.next (D.pt 1) (D.d 1) = D.pt 2 := D.advance F 1
  unfold turn at hd
  rw [h1,h2] at hd
  exact D.warp_spare F hs hi hw hl' (Ne.symm he) 2
    (D.ring_mem.mpr (Or.inr ⟨4,((D.tip_before F 0).symm.trans hd.symm)⟩))

theorem persists (hs : Short W b) (hi : F.Isolated) (hx : F.Free x)
    (h : F.Bent x i j) (hl : l ∈ active x.val) (hli : l ≠ i) (hlj : l ≠ j) :
    F.Bent (F.next x l) i j := by
  obtain ⟨k,hk⟩ := F.far_exists hs hx h
  have e := F.turn_at_square h.left hl hli.symm (F.square_else hs hi hx h hl hli.symm hlj)
  have e' := F.turn_at_square h.right hl hlj.symm
    (F.square_else hs hi hx (F.bent_flip h) hl hlj.symm hli)
  refine ⟨F.keeps hl h.left hli.symm,F.keeps hl h.right hlj.symm,h.diff,?_⟩
  change F.add (F.next (F.next x l) i) j ≠ F.turn x l j
  rw [← e.1,e'.2]
  exact F.far_turn_ne hs hi hk hl hli hlj

structure Flat (x : Points W b) (i : I) : Prop where
  at_x : i ∈ active x.val
  stable : ∀ j ∈ active x.val, j ≠ i → F.turn x i j = F.add x j

theorem flat_next (h : F.Flat x i) (hj : j ∈ active (F.next x i).val) :
    (j = F.add x i ∧ F.turn x i j = i) ∨
      (j ∈ active x.val ∧ j ≠ i ∧ F.turn x i j = F.add x j) := by
  rw [F.exchange h.at_x] at hj
  rcases mem_insert.mp hj with rfl|hj
  · exact Or.inl ⟨rfl,F.back_add h.at_x⟩
  obtain ⟨hn,hj'⟩ := mem_erase.mp hj
  exact Or.inr ⟨hj',hn,h.stable _ hj' hn⟩

theorem flat_free (hx : F.Free x) (h : F.Flat x i) : F.Free (F.next x i) := by
  intro j hj k hk e
  change F.turn x i j = F.turn x i k at e
  rcases F.flat_next h hj with ⟨hj',ej⟩|⟨hj',_,ej⟩ <;>
    rcases F.flat_next h hk with ⟨hk',ek⟩|⟨hk',_,ek⟩
  · exact hj'.trans hk'.symm
  · exact (F.add_fresh hk' h.at_x (ek.symm.trans (e.symm.trans ej))).elim
  · exact (F.add_fresh hj' h.at_x (ej.symm.trans (e.trans ek))).elim
  exact hx hj' hk' (ej.symm.trans (e.trans ek))

theorem flat_back (h : F.Flat x i) : F.Flat (F.next x i) (F.add x i) := by
  refine ⟨(F.star x).adds _ h.at_x,?_⟩
  intro j hj hn
  obtain ⟨_,_,e⟩ := (F.flat_next h hj).resolve_left (fun e => hn e.1)
  change F.add (F.next (F.next x i) (F.add x i)) j = F.turn x i j
  rw [F.back h.at_x,e]

theorem flat_bent (hs : Short W b) (hi : F.Isolated) (hx : F.Free x) (h : F.Flat x i)
    (hb : F.Bent (F.next x i) j k) : F.Bent x j k := by
  have h' := F.flat_back h
  have hn : F.add x i ≠ j := by
    intro e
    exact hb.turn_ne (e ▸ h'.stable k hb.right (fun e' => hb.diff (e.symm.trans e'.symm)))
  have hn' : F.add x i ≠ k := by
    intro e
    exact (F.bent_flip hb).turn_ne
      (e ▸ h'.stable j hb.left (fun e' => hb.diff (e'.trans e)))
  have h0 := F.persists hs hi (F.flat_free hx h) hb h'.at_x hn hn'
  rw [F.back h.at_x] at h0
  exact h0


end FiveSlice

end RankCompetition.NR01.Odd.Slice
