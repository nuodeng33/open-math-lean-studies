module

public import RankCompetition.NR01.GaleFlagRectMask
public import RankCompetition.NR01.ShadowSideOrder

/-!
# Covering the two neighbors after losing one position
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

namespace Minor

open Gon

variable {n L : ℕ} {p : Pair n 9} {X Y : Fin L → Face} {f g : Fin n ↪ Fin L}

def filled (f : Fin n ↪ Fin L) (i : Fin L) := ∃ a, f a = i

theorem one_missing (hl : L ≤ n+1) {i j : Fin L}
    (hi : ¬filled f i) (hj : ¬filled f j) : i = j := by
  let A := univ.image f
  have ha : A.card = n :=
    (card_image_of_injective _ f.injective).trans (by simp)
  have hb : (Aᶜ).card ≤ 1 := by rw [card_compl,Fintype.card_fin,ha];omega
  apply Finset.card_le_one.mp hb
  · exact mem_compl.mpr fun h => hi (by simpa only [A,mem_image,mem_univ,true_and,filled] using h)
  exact mem_compl.mpr fun h => hj (by simpa only [A,mem_image,mem_univ,true_and,filled] using h)

def whole (X Y : Fin L → Face) (g : Fin n ↪ Fin L) (x : Fin L) :=
  ∃ j k, j ≠ k ∧ Disjoint (X x) (Y (g j)) ∧ Disjoint (X x) (Y (g k))

variable [NeZero L] {δ x y : Fin L}

def separate (x y : Fin L) := x ≠ y ∧ x ≠ y+1 ∧ y ≠ x+1

theorem next_whole (hδ : δ ≠ 0)
    (he : ∀ i, Disjoint (X i) (Y i)) (he' : ∀ i, Disjoint (X i) (Y (i+δ)))
    (h : ¬whole X Y g x) : ¬filled g x ∨ ¬filled g (x+δ) := by
  by_contra! hp
  obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := hp
  apply h
  refine ⟨j,k,?_,by rw [hj];exact he x,by rw [hk];exact he' x⟩
  intro e
  exact hδ (add_left_cancel ((hk.symm.trans (congrArg g e.symm)).trans
    (hj.trans (add_zero _).symm)))

theorem one_whole (hl : L ≤ n+1) (hδ : δ ≠ 0)
    (he : ∀ i, Disjoint (X i) (Y i)) (he' : ∀ i, Disjoint (X i) (Y (i+δ)))
    (h : x ≠ y ∧ x ≠ y+δ ∧ y ≠ x+δ) :
    whole X Y g x ∨ whole X Y g y := by
  by_contra! hp
  rcases next_whole hδ he he' hp.1 with a|a <;>
    rcases next_whole hδ he he' hp.2 with b|b
  · exact h.1 (one_missing hl a b)
  · exact h.2.1 (one_missing hl a b)
  · exact h.2.2 (one_missing hl b a)
  exact h.1 (add_right_cancel (one_missing hl a b))

theorem left_whole (hl : L ≤ n+1) (hL : 3 ≤ L)
    (he : ∀ i, Disjoint (X i) (Y i)) (he' : ∀ i, Disjoint (X (i+1)) (Y i))
    (h : separate x y) : whole X Y g x ∨ whole X Y g y := by
  have h₁ : (1 : Fin L) ≠ 0 := fun h => (Cubic.cyclic_step hL (0:Fin L)).1 (by rw [h,add_zero])
  apply one_whole hl (neg_ne_zero.mpr h₁) he
  · intro i
    simpa only [add_assoc,neg_add_cancel,add_zero] using he' (i + -1)
  refine ⟨h.1,?_,?_⟩
  · intro e
    exact h.2.2 (by rw [e,add_assoc,neg_add_cancel,add_zero])
  intro e
  exact h.2.1 (by rw [e,add_assoc,neg_add_cancel,add_zero])

theorem right_whole (hl : L ≤ n+1) (hL : 3 ≤ L)
    (he : ∀ i, Disjoint (X i) (Y i)) (he' : ∀ i, Disjoint (X (i+1)) (Y i))
    (h : separate x y) : whole Y X f x ∨ whole Y X f y := by
  have h₁ : (1 : Fin L) ≠ 0 := fun h => (Cubic.cyclic_step hL (0:Fin L)).1 (by rw [h,add_zero])
  exact one_whole hl h₁ (fun i => (he i).symm) (fun i => (he' i).symm) h

end Minor


end RankCompetition.NR01.Gale.Flag
