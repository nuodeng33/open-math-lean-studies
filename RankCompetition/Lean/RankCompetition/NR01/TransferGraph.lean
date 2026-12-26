module

public import RankCompetition.NR01.TransferCodes

/-! A graph on the factor labels. Each chosen mask is an independent
set, and the part of the mask on the remaining labels is maximal there.
Branching at one label fixes its entire closed neighborhood. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer

structure Conflicts (I : Type*) where
  near : I → Finset I
  refl : ∀ i, i ∈ near i
  symm : ∀ {i j}, i ∈ near j → j ∈ near i

variable {I V : Type*} [DecidableEq I] {A : V → Finset I}
  {W : Finset V} {s : Finset I} {g : Conflicts I} {i j : I}

def restrictVertices (A : V → Finset I) (W : Finset V) (i : I) :=
  W.filter (fun x => i ∈ A x)

lemma Reversible.restrict (h : Reversible A) (W : Finset V) :
    Reversible (fun x : W => A x.val) := by
  obtain ⟨P,h₀,h₁,h₂⟩ := h
  exact ⟨fun x => P x.val,fun x => h₀ x.val,
    fun x y e f => Subtype.ext (h₁ x.val y.val e f),
    fun x y e f => Subtype.ext (h₂ x.val y.val e f)⟩

namespace Conflicts

def neighbors (g : Conflicts I) (s : Finset I) (i : I) := g.near i ∩ s

lemma neighbors_mem (g : Conflicts I) (hi : i ∈ s) : i ∈ g.neighbors s i :=
  mem_inter.mpr ⟨g.refl i,hi⟩

lemma neighbors_swap (hi : i ∈ s) (h : j ∈ g.neighbors s i) : i ∈ g.neighbors s j :=
  mem_inter.mpr ⟨g.symm (mem_inter.mp h).1,hi⟩

lemma neighbors_sub (g : Conflicts I) (s : Finset I) (i : I) :
    g.neighbors s i ⊆ s := inter_subset_right

lemma drop_card (g : Conflicts I) (s : Finset I) (i : I) :
    (s \ g.near i).card = s.card - (g.neighbors s i).card := by
  exact card_sdiff

lemma drop_lt (g : Conflicts I) (hi : i ∈ s) : (s \ g.near i).card < s.card := by
  have h := card_pos.mpr (show (g.neighbors s i).Nonempty from ⟨i,g.neighbors_mem hi⟩)
  have h' := card_le_card (g.neighbors_sub s i)
  rw [drop_card]
  omega

structure State (g : Conflicts I) (A : V → Finset I) (W : Finset V) (s : Finset I) : Prop where
  fixed : ∀ x ∈ W, ∀ y ∈ W, ∀ i, i ∉ s → (i ∈ A x ↔ i ∈ A y)
  free : ∀ x ∈ W, ∀ i ∈ A x, ∀ j ∈ A x, j ∈ g.near i → i = j
  maximal : ∀ x ∈ W, ∀ i ∈ s, ∃ j ∈ g.neighbors s i, j ∈ A x

lemma State.cut (h : g.State A W s) (i : I) :
    g.State A (restrictVertices A W i) (s \ g.near i) := by
  constructor
  · intro x hx y hy j hj
    obtain ⟨hx,hxi⟩ := mem_filter.mp hx
    obtain ⟨hy,hyi⟩ := mem_filter.mp hy
    by_cases hs : j ∈ s
    · have he : j ∈ g.near i :=
        by_contra fun hn => hj (mem_sdiff.mpr ⟨hs,hn⟩)
      exact ⟨fun hu => (h.free x hx i hxi j hu he) ▸ hyi,
        fun hu => (h.free y hy i hyi j hu he) ▸ hxi⟩
    exact h.fixed x hx y hy j hs
  · exact fun x hx => h.free x (mem_filter.mp hx).1
  intro x hx j hj
  obtain ⟨hx,hxi⟩ := mem_filter.mp hx
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hj
  obtain ⟨k,hk,hxk⟩ := h.maximal x hx j hs
  obtain ⟨hk,hks⟩ := mem_inter.mp hk
  refine ⟨k,mem_inter.mpr ⟨hk,mem_sdiff.mpr ⟨hks,?_⟩⟩,hxk⟩
  intro he
  have he' := h.free x hx i hxi k hxk he
  subst k
  exact hn (g.symm hk)

def settled (g : Conflicts I) (s : Finset I) (i : I) :=
  (g.neighbors s i).card = 3 ∧ ∀ j ∈ g.neighbors s i, g.neighbors s j = g.neighbors s i

lemma settled_move (hi : i ∈ s) (h : j ∈ g.neighbors s i)
    (hj : g.settled s j) : g.settled s i := by
  have he := hj.2 _ (neighbors_swap hi h)
  refine ⟨he ▸ hj.1,?_⟩
  intro k hk
  rw [he] at hk ⊢
  exact hj.2 k hk

lemma settled_partition (h : ∀ i ∈ s, g.settled s i) :
    let S := s.image (g.neighbors s)
    S.biUnion id = s ∧ (↑S : Set (Finset I)).PairwiseDisjoint id ∧ ∀ B ∈ S, B.card = 3 := by
  refine ⟨?_,?_,?_⟩
  · ext i
    constructor
    · intro hi
      obtain ⟨B,hB,hbi⟩ := mem_biUnion.mp hi
      obtain ⟨k,_,rfl⟩ := mem_image.mp hB
      exact g.neighbors_sub _ _ hbi
    intro hi
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hi,g.neighbors_mem hi⟩
  · intro B hB C hC hne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hB
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hC
    apply disjoint_left.mpr
    intro k hki hkj
    exact hne (((h i hi).2 k hki).symm.trans ((h j hj).2 k hkj))
  · intro B hB
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hB
    exact (h i hi).1

lemma State.settled_choice (h : g.State A W s) (hs : ∀ i ∈ s, g.settled s i)
    (B : Finset I) (hB : B ∈ s.image (g.neighbors s)) (x : W) :
    (A x.val ∩ B).card = 1 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hB
  obtain ⟨j,hj,hx⟩ := h.maximal _ x.property i hi
  apply card_eq_one.mpr
  refine ⟨j,?_⟩
  ext l
  rw [mem_singleton]
  constructor
  · intro hl
    obtain ⟨hl,he⟩ := mem_inter.mp hl
    rw [← (hs i hi).2 _ hj] at he
    exact (h.free _ x.property j hx l hl (mem_inter.mp he).1).symm
  rintro rfl
  exact mem_inter.mpr ⟨hx,hj⟩

end Conflicts

end RankCompetition.NR01.Transfer
