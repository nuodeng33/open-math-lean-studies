module

public import StructureCompetition.Intrinsic.Symmetry

/-! Deleting a nonempty passive factor preserves full component images, including disconnected factors. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Presentations
open RealProjection SemiGeometry Contact
variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {q : Q → P}
  {X : Type} [PseudoMetricSpace X] {f : P → X}

theorem sections_through_points (f : P → X)
    (hc : Continuous q) (ho : IsOpenMap q) (hs : Function.Surjective q)
    (split : ∀ x : Q, ∃ s : P → Q, Continuous s ∧ (∀ y, q (s y) = y) ∧ s (q x) = x)
    (j : ConnectedComponents (robustLocus (f ∘ q))) :
    ∃ i : ConnectedComponents (robustLocus f),
      q '' componentSet (f ∘ q) j = componentSet f i := by
  obtain ⟨i,sub,_⟩ := theorem2_component_maps_into f hc ho hs j
  obtain ⟨x,hx⟩ := componentSet_nonempty (f ∘ q) j
  obtain ⟨s,cs,eq,fix⟩ := split x
  have ok : s '' componentSet f i ⊆ robustLocus (f ∘ q) := by
    rw [theorem2_robustLocus_comp f hc ho hs]
    rintro _ ⟨y,hy,rfl⟩
    exact show q (s y) ∈ robustLocus f by rw [eq];exact componentSet_subset_robustLocus f i hy
  obtain ⟨j',ss⟩ := connected_subset_robustLocus_subset_component _
    ((isConnected_componentSet f i).image s cs.continuousOn) ok
  have he : j = j' := by
    by_contra ne
    exact Set.disjoint_left.mp (componentSet_disjoint_of_ne _ ne) hx
      (ss ⟨q x,sub ⟨x,hx,rfl⟩,fix⟩)
  subst j'
  exact ⟨i,Subset.antisymm sub fun y hy => ⟨s y,ss ⟨y,hy,rfl⟩,eq y⟩⟩

theorem passive_components (f : P → X) [Nonempty Q]
    (j : ConnectedComponents (robustLocus (f ∘ (Prod.fst : P × Q → P)))) :
    ∃ i : ConnectedComponents (robustLocus f),
      Prod.fst '' componentSet (f ∘ Prod.fst) j = componentSet f i :=
  sections_through_points f continuous_fst isOpenMap_fst
    (fun p => ⟨(p,Classical.arbitrary Q),rfl⟩) (fun x =>
      ⟨fun y => (y,x.2),continuous_id.prodMk continuous_const,fun _ => rfl,rfl⟩) j

end Presentations

end
end StructureCompetition.Intrinsic
