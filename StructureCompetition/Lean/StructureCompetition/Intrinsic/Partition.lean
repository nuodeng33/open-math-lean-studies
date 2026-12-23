module

public import StructureCompetition.Intrinsic.Transport

/-! A disjoint open connected partition computes the genuine component menu. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Presentations
open RealProjection SemiGeometry Contact
variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {q : Q → P}
  {X : Type} [PseudoMetricSpace X] {f : P → X}

variable {ι : Type} {U : ι → Set P}

structure Partition (f : P → X) (U : ι → Set P) : Prop where
  opened : ∀ i, IsOpen (U i)
  conn : ∀ i, IsConnected (U i)
  apart : ∀ i j, i ≠ j → Disjoint (U i) (U j)
  cover : robustLocus f = ⋃ i, U i

namespace Partition

theorem identify (h : Partition f U) {i : ι} {c : ConnectedComponents (robustLocus f)}
    {x : P} (hi : x ∈ U i) (hx : x ∈ componentSet f c) :
    componentSet f c = U i := by
  let V := ⋃ j ∈ {j | i ≠ j}, U j
  have op : IsOpen V := isOpen_iUnion fun _ => isOpen_iUnion fun _ => h.opened _
  have dis : Disjoint (U i) V := Set.disjoint_left.mpr fun _ hy hm => by
    obtain ⟨j,hj,h'⟩ := mem_iUnion₂.mp hm
    exact Set.disjoint_left.mp (h.apart i j hj) hy h'
  have sub : componentSet f c ⊆ U i ∪ V := by
    intro y hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp (h.cover.subset (componentSet_subset_robustLocus _ _ hy))
    by_cases e : i = j
    · exact Or.inl (e.symm ▸ hj)
    exact Or.inr (mem_iUnion₂.mpr ⟨j,e,hj⟩)
  apply Subset.antisymm ((isConnected_componentSet f c).isPreconnected.subset_left_of_subset_union
    (h.opened i) op dis sub ⟨x,hx,hi⟩)
  have inside : U i ⊆ robustLocus f :=
    (subset_iUnion U i).trans h.cover.symm.subset
  obtain ⟨j,hj⟩ := connected_subset_robustLocus_subset_component f (h.conn i) inside
  have eq : c = j := by
    by_contra bad
    exact Set.disjoint_left.mp (componentSet_disjoint_of_ne f bad) hx (hj hi)
  exact eq.symm ▸ hj

theorem family (h : Partition f U) :
    range (fun j => f '' componentSet f j) = range (fun i => f '' U i) := by
  ext S
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨x,hx⟩ := componentSet_nonempty f j
    obtain ⟨i,hi⟩ := mem_iUnion.mp (h.cover.subset (componentSet_subset_robustLocus _ _ hx))
    exact ⟨i,congrArg (Set.image f) (h.identify hi hx).symm⟩
  rintro ⟨i,rfl⟩
  obtain ⟨x,hx⟩ := (h.conn i).nonempty
  have hr : x ∈ robustLocus f := h.cover.symm.subset (mem_iUnion.mpr ⟨i,hx⟩)
  exact ⟨ConnectedComponents.mk ⟨x,hr⟩,congrArg (Set.image f)
    (h.identify hx ⟨hr,rfl⟩)⟩

theorem errors [Nonempty ι] (h : Partition f U)
    {K : Set X} (hk : IsCompact K) (hn : K.Nonempty) :
    (∀ j ≥ 1, W_R f K j = W (fun i => f '' U i) K j) ∧
      W_inf_R f K = W_inf (fun i => f '' U i) K := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  obtain ⟨j,_⟩ := h.family.symm.subset (mem_range_self i)
  let : Nonempty (ConnectedComponents (robustLocus f)) := ⟨j⟩
  exact same_family (fun c => (componentSet_nonempty f c).image _)
    (fun k => (h.conn k).nonempty.image _) h.family hk hn

end Partition

end Presentations

end
end StructureCompetition.Intrinsic
