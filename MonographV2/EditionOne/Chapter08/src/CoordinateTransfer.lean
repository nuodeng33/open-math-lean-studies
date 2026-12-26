module
public import ChapterEight
public import Mathlib.Topology.Homeomorph.Defs
@[expose] public section
namespace StructureCompetition.ChapterEight
open Set Filter Topology
variable {P Q E : Type*} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace E]

/-- A coordinate homeomorphism on the retained parameter does not change its robust locus;
the surjectivity assumption below is imposed anyway on every retained presentation. -/
theorem robust_uncoord (q : Q → P) (hs : Function.Surjective q) (e : P ≃ₜ E) :
    robustLocus (e ∘ q) ⊆ robustLocus q := by
  apply interior_maximal _ (isOpen_robustLocus (e ∘ q))
  intro p hp U hU
  have hh := (robustLocus_subset_openLocus _ hp) U hU
  rw [(e.surjective.comp hs).range_eq, closure_univ, nhdsWithin_univ] at hh
  rw [hs.range_eq, closure_univ, nhdsWithin_univ]
  have h := e.continuous.continuousAt.preimage_mem_nhds hh
  apply Filter.mem_of_superset h
  rintro z ⟨u,hu,huz⟩
  exact ⟨u,hu,e.injective huz⟩

theorem dense_robust_uncoord (q : Q → P) (hs : Function.Surjective q) (e : P ≃ₜ E)
    (h : Dense ((e ∘ q) '' robustLocus (e ∘ q))) : Dense (q '' robustLocus q) := by
  rw [dense_iff_inter_open]
  intro U hU hUn
  obtain ⟨_,⟨⟨u,hu,rfl⟩,w,hw,heq⟩⟩ :=
    h.inter_open_nonempty (e '' U) (e.isOpenMap _ hU) (hUn.image e)
  have hwu : q w = u := e.injective heq
  exact ⟨u, hu, w, robust_uncoord q hs e hw, hwu⟩

end StructureCompetition.ChapterEight
