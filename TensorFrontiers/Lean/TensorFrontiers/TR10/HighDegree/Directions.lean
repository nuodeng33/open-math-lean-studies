module

public import TensorFrontiers.TR10.HighDegree.Limits

/-! The spaces of first-slot variations, including the base value. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.HighDegree

variable {d n r : ℕ}

abbrev Plane (r : ℕ) := Submodule ℂ (Space r)

def pivot (m : Family d n r) (I : Finset (Fin d)) (x : Config d n)
    (z : Option (↥I × Space n)) : Space r :=
    match z with
    | none => m x
    | some (i,u) => m (Function.update x i.val u)

def dirs (m : Family d n r) (x : Config d n) (I : Finset (Fin d)) : Plane r :=
  Submodule.span ℂ (Set.range (pivot m I x))

variable {m : Family d n r} {x : Config d n} {I J : Finset (Fin d)} {P : Plane r}

theorem dirs_base (m : Family d n r) (x : Config d n) (I : Finset (Fin d)) :
    m x ∈ dirs m x I := Submodule.subset_span ⟨none, rfl⟩

theorem dirs_update {i : Fin d} (hi : i ∈ I) (u : Space n) :
    m (Function.update x i u) ∈ dirs m x I :=
  Submodule.subset_span ⟨some (⟨i, hi⟩, u), rfl⟩

theorem dirs_le (hb : m x ∈ P)
    (hu : ∀ i ∈ I, ∀ u, m (Function.update x i u) ∈ P) : dirs m x I ≤ P := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨z, rfl⟩
  rcases z with (_ | ⟨⟨i, hi⟩, u⟩)
  · exact hb
  · exact hu i hi u

theorem dirs_mono (h : I ⊆ J) : dirs m x I ≤ dirs m x J :=
  dirs_le (dirs_base _ _ _) fun _ hi u => dirs_update (h hi) u

theorem dirs_union (m : Family d n r) (x : Config d n) (I J : Finset (Fin d)) :
    dirs m x (I ∪ J) = dirs m x I ⊔ dirs m x J := by
  apply le_antisymm _ (sup_le (dirs_mono subset_union_left) (dirs_mono subset_union_right))
  apply dirs_le (Submodule.mem_sup_left (dirs_base _ _ _))
  intro i hi u
  rcases mem_union.mp hi with h | h
  · exact Submodule.mem_sup_left (dirs_update h u)
  · exact Submodule.mem_sup_right (dirs_update h u)

theorem dirs_empty (m : Family d n r) (x : Config d n) :
    dirs m x ∅ = Submodule.span ℂ {m x} := by
  apply le_antisymm
  · exact dirs_le (Submodule.subset_span rfl) fun i hi => by simp at hi
  exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (dirs_base _ _ _))

theorem dirs_insert (m : Family d n r) (x : Config d n) (i : Fin d) (I : Finset (Fin d)) :
    dirs m x (insert i I) = dirs m x I ⊔ dirs m x {i} := by
  rw [← dirs_union, Finset.union_singleton]

theorem dirs_rank (m : Family d n r) (x : Config d n) (I : Finset (Fin d)) :
    finrank ℂ (dirs m x I) ≤ r := by
  simpa only [Space, finrank_pi, Fintype.card_fin] using (dirs m x I).finrank_le

theorem rank_open {α β : Type} [TopologicalSpace α] (f : α → β → Space r)
    (hf : ∀ j, Continuous fun y => f y j) (x : α) :
    ∀ᶠ y in 𝓝 x, finrank ℂ (Submodule.span ℂ (Set.range (f x))) ≤
      finrank ℂ (Submodule.span ℂ (Set.range (f y))) := by
  obtain ⟨κ, a, _, he, hi⟩ := exists_linearIndependent' ℂ (f x)
  have hfκ : Finite κ := hi.finite
  let _ := Fintype.ofFinite κ
  have hc : Continuous fun y => f y ∘ a := continuous_pi fun i => hf (a i)
  filter_upwards [(hc.tendsto x).eventually hi.eventually] with y hy
  rw [← he, finrank_span_eq_card hi, ← finrank_span_eq_card hy]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

theorem dirs_open (hm : Continuous m) (x : Config d n) (I : Finset (Fin d)) :
    ∀ᶠ y in 𝓝 x, finrank ℂ (dirs m x I) ≤ finrank ℂ (dirs m y I) := by
  refine rank_open (pivot m I) ?_ x
  rintro (_ | ⟨i, u⟩)
  · exact hm
  · exact hm.comp (continuous_id.update _ continuous_const)

/-- The listed slots already give the maximal affine tangent dimension
at a point where the evaluation is nonzero. -/
structure Large (m : Family d n r) (x : Config d n) (I : Finset (Fin d)) : Prop where
  nz : m x ≠ 0
  bound : ∀ y, m y ≠ 0 → finrank ℂ (dirs m y univ) ≤ finrank ℂ (dirs m x I)

theorem Large.all (h : Large m x I) : dirs m x I = dirs m x univ :=
  Submodule.eq_of_le_of_finrank_le (dirs_mono (subset_univ _)) (h.bound x h.nz)

theorem Large.mono (h : Large m x I) (hIJ : I ⊆ J) : Large m x J :=
  ⟨h.nz, fun y hy => (h.bound y hy).trans (Submodule.finrank_mono (dirs_mono hIJ))⟩

theorem Large.near (h : Large m x I) (hm : Continuous m) :
    ∀ᶠ y in 𝓝 x, Large m y I := by
  filter_upwards [(hm.tendsto x).eventually_ne h.nz, dirs_open hm x I] with y hy hr
  exact ⟨hy, fun z hz => (h.bound z hz).trans hr⟩

theorem Large.update_mem (h : Large m x I) (i : Fin d) (u : Space n) :
    m (Function.update x i u) ∈ dirs m x I := by
  rw [h.all]
  exact dirs_update (mem_univ _) _

end TensorFrontiers.TR10.HighDegree
