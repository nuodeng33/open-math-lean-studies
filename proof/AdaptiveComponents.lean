module
public import ChapterEight
public import StructureCompetition.StableCore.CoreEquivalence
@[expose] public section
namespace StructureCompetition.ChapterEight
open Set Filter Topology
variable {P Q Y : Type*} [TopologicalSpace P] [TopologicalSpace Q] [PseudoMetricSpace Y]

/-- Both actual upstairs component policies, not merely a surrogate target value, have the
same adaptive error as the retained computation. This includes singular changes of parameter. -/
theorem adaptive_component_errors (f : P → Y) (q : Q → P) (hf : Continuous f)
    (hq : Continuous q) (hs : Function.Surjective q)
    (hR : Dense (q '' robustLocus q))
    (hF : closure (f '' robustLocus f) = closure (range f)) (K : Set Y) :
    W_inf_R (f ∘ q) K = W_inf_target f K ∧
    W_inf_M (f ∘ q) K = W_inf_target f K := by
  have hd := dense_robust_comp f q hf hq hs hR hF
  have hg : closure ((f ∘ q) '' robustLocus (f ∘ q)) = closure (range (f ∘ q)) := by
    rwa [range_comp_of_surjective f hs]
  have hm := dense_stableCore_of_dense_robustLocus (f ∘ q) hg
  exact ⟨(W_inf_R_eq_target _ K hg).trans (W_inf_target_comp f hs K),
         (W_inf_M_eq_target _ K hm).trans (W_inf_target_comp f hs K)⟩

/-- A concrete finite menu covering the output range, e.g. the global spectral menu, discharges
the downstairs robust-output density hypothesis, without a generic transversality assumption. -/
theorem dense_of_component_cover (f : P → Y) (T : Finset (ConnectedComponents (robustLocus f)))
    (hT : range f ⊆ ⋃ c ∈ T, closure (f '' componentSet f c)) :
    closure (f '' robustLocus f) = closure (range f) := by
  apply Set.Subset.antisymm (closure_mono (image_subset_range _ _))
  apply closure_minimal _ isClosed_closure
  intro y hy
  obtain ⟨c, hc⟩ := mem_iUnion.mp (hT hy)
  obtain ⟨_, hc'⟩ := mem_iUnion.mp hc
  exact closure_mono (image_mono (componentSet_subset_robustLocus f c)) hc'

/-- Nonempty outputs supply an actual component upstairs for each of the two policies. -/
theorem upstairs_nonempty [Nonempty P] (f : P → Y) (q : Q → P) (hf : Continuous f)
    (hq : Continuous q) (hs : Function.Surjective q)
    (hR : Dense (q '' robustLocus q))
    (hF : closure (f '' robustLocus f) = closure (range f)) :
    Nonempty (ConnectedComponents (robustLocus (f ∘ q))) ∧
    Nonempty (ConnectedComponents (stableCore (f ∘ q))) := by
  have hd := dense_robust_comp f q hf hq hs hR hF
  have ne : (closure (range f)).Nonempty := (range_nonempty f).mono subset_closure
  rw [← hd, closure_nonempty_iff] at ne
  obtain ⟨_,u,hu,rfl⟩ := ne
  exact ⟨⟨ConnectedComponents.mk ⟨u,hu⟩⟩,
    ⟨ConnectedComponents.mk ⟨u,robustLocus_subset_stableCore _ hu⟩⟩⟩

end StructureCompetition.ChapterEight
