module

public import RankCompetition.NR01.TransferCubePin

/-! Distinct live support sides cannot be nested. A side also
has a unique opposite support, even if there are several labels
with the same positive set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.SpanCuts.Cube

variable {I V : Type*} [Fintype I] {F : V → I → ℝ} {W U : Finset V}
  {i j k l t : I}

structure Edge (F : V → I → ℝ) (W : Finset V) (i j : I) : Prop where
  first : live F W i
  second : live F W j
  apart : separate F W i j

omit [Fintype I] in
lemma Edge.swap (e : Edge F W i j) : Edge F W j i :=
  ⟨e.second,e.first,e.apart.swap⟩

omit [Fintype I] in
lemma Edge.disjoint (e : Edge F W i j) : Disjoint (hit F W i) (hit F W j) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨hx,hx'⟩ := mem_hit.mp hx
  exact (e.apart _ hx).elim hx' (mem_hit.mp hy).2

omit [Fintype I] in
lemma Edge.distinct (e : Edge F W i j) : hit F W i ≠ hit F W j := by
  intro h
  obtain ⟨x,hx⟩ := hit_live e.first
  exact disjoint_left.mp e.disjoint hx (h ▸ hx)

omit [Fintype I] in
lemma Edge.sub (e : Edge F W i j) : hit F W i ⊆ emptyAt F W j := by
  intro x hx
  obtain ⟨hx,hi⟩ := mem_hit.mp hx
  exact mem_filter.mpr ⟨hx,(e.apart _ hx).resolve_left hi⟩

omit [Fintype I] in
lemma hit_smul {c : ℝ} (hc : 0 < c) (he : ∀ x ∈ W, F x i = c * F x j) :
    hit F W i = hit F W j := by
  ext x
  by_cases hx : x ∈ W
  · simp [hit,hx,he _ hx,hc.ne']
  simp [hit,hx]

lemma Large.ratio (h : Large F W) (e : Edge F W i j)
    (ht : live F W k) (hz : hit F W j ⊆ emptyAt F W k) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ W, F x k = c * F x i := by
  obtain ⟨c,hc⟩ := h.pin e.first e.swap.sub (h.wide e.second) (LinearMap.proj k)
    (fun _ hx => (mem_filter.mp (hz hx)).2)
  refine ⟨c,?_,hc⟩
  obtain ⟨x,hx,hk⟩ := ht
  have hp := (h.nn _ hx k).lt_of_ne hk.symm
  exact pos_of_mul_pos_left (hp.trans_eq (hc x hx)) (h.nn _ hx i)

lemma Large.nested (h : Large F W) (e : Edge F W i j) (ht : live F W k)
    (hs : hit F W k ⊆ hit F W i) : hit F W k = hit F W i := by
  have hz : hit F W j ⊆ emptyAt F W k := by
    intro x hx
    have hw := (mem_hit.mp hx).1
    exact mem_filter.mpr ⟨hw,by_contra fun he =>
      disjoint_left.mp e.disjoint (hs (mem_hit.mpr ⟨hw,he⟩)) hx⟩
  obtain ⟨c,hc,he⟩ := h.ratio e ht hz
  exact hit_smul hc he

lemma Large.opposite (h : Large F W) (e : Edge F W i j) (e' : Edge F W k l)
    (hs : hit F W i = hit F W k) : hit F W j = hit F W l := by
  obtain ⟨c,hc,he⟩ := h.ratio e'.swap e.second (by rw [← hs];exact e.sub)
  exact hit_smul hc he

lemma Large.survive (h : Large F W) (e : Edge F W i j) (ht : live F W k)
    (hs : hit F W k ≠ hit F W i) : live F (emptyAt F W i) k := by
  by_contra he
  apply hs (h.nested e ht ?_)
  intro x hx
  obtain ⟨hx,hk⟩ := mem_hit.mp hx
  exact mem_hit.mpr ⟨hx,fun hi => he ⟨x,mem_filter.mpr ⟨hx,hi⟩,hk⟩⟩

end RankCompetition.NR01.Transfer.SpanCuts.Cube
