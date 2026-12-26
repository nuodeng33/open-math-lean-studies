module

public import TensorFrontiers.TR10.Cubic.Normalize.Bypass
public import TensorFrontiers.TR10.Cubic.Normalize.Euler

/-! Star and exterior connectivity from panel adjacency and the edge wheels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Normalize

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

variable {α : Type} [Fintype α] [DecidableEq α]
    {V : Submodule ℂ (α → ℂ)} {p : κ → α → ℂ}
    {i j k : α} {f g : κ} {S : Finset κ}

omit [DecidableEq κ] in
theorem Exit.step (E : Exit p i) (ht : Tetra p V) (hp : Paired p)
    (h : Panel p f g) : exterior p i (E.next f) (E.next g) := by
  by_cases hf : p f i = 0
  · rw [E.stays f hf]
    by_cases hg : p g i = 0
    · rw [E.stays g hg]
      exact Relation.ReflTransGen.single ⟨hf,hg,h⟩
    rw [E.unique g f hg h.symm hf]
    exact .refl
  by_cases hg : p g i = 0
  · rw [E.unique f g hf h hg, E.stays g hg]
    exact .refl
  obtain ⟨j,k,hjk,hji,hki,hfj,hfk,hgj,hgk⟩ := h.nonstar_edge hf hg
  obtain ⟨W⟩ := hp.wheel j k hjk ⟨f,hfj,hfk⟩
  have hu : f ∈ edge p j k := mem_filter.mpr ⟨mem_univ _, hfj, hfk⟩
  have hv : g ∈ edge p j k := mem_filter.mpr ⟨mem_univ _, hgj, hgk⟩
  exact W.bypass E ht ⟨f,hu⟩ ⟨g,hv⟩ hf hg hji hki

omit [DecidableEq κ] in
theorem Exit.connected (E : Exit p i) (ht : Tetra p V) (hd : DualData p) (hp : Paired p)
    (hf : p f i = 0) (hg : p g i = 0) : exterior p i f g := by
  have hpath : exterior p i (E.next f) (E.next g) := by
    clear hf hg
    induction hd.joined f g with
    | refl => exact .refl
    | tail _ he ih => exact Relation.ReflTransGen.trans ih (E.step ht hp he)
  rwa [E.stays _ hf, E.stays _ hg] at hpath

theorem outside_region (ht : Tetra p V) (hd : DualData p) (hp : Paired p)
    (hs : ∀ t, t ∈ S ↔ p t i ≠ 0) : Region p Sᶜ (univ.erase i) := by
  obtain ⟨E⟩ := exit_exists hp i
  have hout (t : κ) : t ∈ Sᶜ ↔ p t i = 0 := by simp [hs t]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨u,_⟩ := hd.all.active
    exact ⟨E.next u,(hout _).mpr (E.off _)⟩
  · intro j
    constructor
    · intro hj
      obtain ⟨f,_,hf⟩ := (hd.all.cover j).mp (mem_univ _)
      by_cases hn : p f i = 0
      · exact ⟨f,(hout _).mpr hn,hf⟩
      exact ⟨E.next f,(hout _).mpr (E.off _), Panel.keep ht (E.leaves f hn)
        hn (E.off _) (mem_erase.mp hj).1 hf⟩
    rintro ⟨f,hf,hj⟩
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    exact hj ((hout _).mp hf)
  intro f hf g hg
  have he := E.connected ht hd hp ((hout _).mp hf) ((hout _).mp hg)
  clear hf hg
  induction he with
  | refl => exact .refl
  | tail _ h ih => exact Relation.ReflTransGen.tail ih ⟨(hout _).mpr h.2.1, Panel.difference ht h.2.2⟩

omit [DecidableEq κ] in
theorem star_region (ht : Tetra p V) (hd : DualData p)
    {N : Finset α} (hs : ∀ t, t ∈ S ↔ p t i ≠ 0) (hn : ∀ j, j ∈ N ↔ shares p i j) :
    Region p S N := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨t,_,ht'⟩ := (hd.all.cover i).mp (mem_univ _)
    exact ⟨t,(hs _).mpr ht'⟩
  · intro j
    rw [hn]
    simp only [shares, hs]
  intro f hf g hg
  have hh := hd.star i f g ((hs _).mp hf) ((hs _).mp hg)
  clear hf hg
  induction hh with
  | refl => exact .refl
  | tail _ h ih => exact Relation.ReflTransGen.tail ih ⟨(hs _).mpr h.2.2, Panel.difference ht h.1⟩

/-- An ordinary or distinguished patch without any local connectedness
or local algebraic kernel premise. -/
theorem patch_of_graph (ht : Tetra p V) (hd : DualData p) (hp : Paired p)
    {N B : Finset α} {c A : κ → ℂ}
    (hs : ∀ t, t ∈ S ↔ p t i ≠ 0)
    (hn : ∀ j, j ∈ N ↔ shares p i j)
    (hom : (N \ B).card ≤ 3)
    (hsize : S.card + 6 ≤ 2 * N.card)
    (he : entryCount p S N + 8 ≤ 2 * S.card + 5 * N.card)
    (hext : External p N)
    (hdef : Defect p c A S N) : Patch p c i A S N B :=
  let h := star_region ht hd hs hn
  ⟨hs, h, outside_region ht hd hp hs, hom, hsize, budget_of_count h ht he, hext, hdef⟩

end TensorFrontiers.TR10.Cubic.Normalize
