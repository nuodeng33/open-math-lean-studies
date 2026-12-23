module

public import StructureCompetition.Presentation
public import StructureCompetition.StableCore.CoreEquivalence
public import StructureCompetition.RealProjection.Coordinates

/-! INTRINSIC §§1–2 and STABLE-CORE §1. Connected identity data give exactly one robust component. -/
@[expose] public section
namespace StructureCompetition.IntrinsicExamples
open Set Filter Topology RealProjection
open scoped Classical
noncomputable section

theorem open_full {P X : Type*} [TopologicalSpace P] [TopologicalSpace X] {f : P → X}
    (op : IsOpenMap f) : robustLocus f = univ := by
  have h : openLocus f = univ := by
    apply Set.eq_univ_of_forall
    intro x U hx
    obtain ⟨V,sub,ho,mem⟩ := mem_nhds_iff.mp hx
    exact nhdsWithin_le_nhds (mem_of_superset
      ((op V ho).mem_nhds (mem_image_of_mem f mem)) (image_mono sub))
  rw [robustLocus,h,interior_univ]

theorem identity_component {L : Type*} [TopologicalSpace L] [ConnectedSpace L] :
    ∃ c : ConnectedComponents (robustLocus (id : L → L)),
      componentSet id c = univ ∧ ∀ d, d = c := by
  have full : robustLocus (id : L → L) = univ := open_full (fun U h => by rwa [Set.image_id])
  obtain ⟨c,h⟩ := connected_subset_robustLocus_subset_component (id : L → L)
    isConnected_univ full.symm.subset
  refine ⟨c,Set.Subset.antisymm (subset_univ _) h,?_⟩
  intro d
  by_contra ne
  obtain ⟨x,hx⟩ := componentSet_nonempty id d
  exact Set.disjoint_left.mp (componentSet_disjoint_of_ne id ne) hx (h trivial)

theorem identity_errors {L : Type*} [PseudoMetricSpace L] [ConnectedSpace L]
    {K : Set L} (compact : IsCompact K) (ne : K.Nonempty) :
    (∀ j ≥ 1, W_R (id : L → L) K j = 0) ∧ W_inf_R (id : L → L) K = 0 := by
  obtain ⟨c,all,_⟩ := identity_component (L:=L)
  let S := fun k : ConnectedComponents (robustLocus (id : L → L)) => id '' componentSet id k
  let _ : Nonempty (ConnectedComponents (robustLocus (id : L → L))) := ⟨c⟩
  have live (k) : (S k).Nonempty := (componentSet_nonempty id k).image _
  have lower := W_inf_nonneg S compact ne
  have bound (j : ℕ) (hj : 1 ≤ j) : W S K j ≤ 0 := by
    refine (W_le_menuErr S compact ne {c} (Finset.singleton_nonempty _) (by simpa using hj)).trans ?_
    rw [menuErr_le_iff _ ne _ _ _ compact]
    intro x _
    simp only [menuPointErr,Finset.inf'_singleton,strategyErr,closedAttainable,S,
      all,Set.image_id,closure_univ]
    exact (Metric.infDist_zero_of_mem (Set.mem_univ x)).le
  exact ⟨fun j hj => le_antisymm (bound j hj) (lower.trans (W_inf_le_W S compact ne live hj)),
    le_antisymm ((W_inf_le_W S compact ne live le_rfl).trans (bound 1 le_rfl)) lower⟩

end
end StructureCompetition.IntrinsicExamples
