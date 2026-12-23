module

public import StructureCompetition.Intrinsic.AllNorms
public import Mathlib.Topology.LocalAtTarget

/-! Clopen images of components under the proper open map restricted to any base subset. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Presentations
open RealProjection SemiGeometry Contact
variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {q : Q → P}
  {X : Type} [PseudoMetricSpace X] {f : P → X}

lemma component_image {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [LocallyConnectedSpace Y] {p : Y → Z} (hp : Continuous p)
    (ho : IsOpenMap p) (hc : IsClosedMap p) (y : Y) :
    p '' connectedComponent y = connectedComponent (p y) := by
  have cl : IsClopen (p '' connectedComponent y) :=
    ⟨hc _ isClosed_connectedComponent,ho _ isOpen_connectedComponent⟩
  exact Subset.antisymm (hp.image_connectedComponent_subset y)
    (isPreconnected_connectedComponent.subset_isClopen cl
      ⟨p y,mem_connectedComponent,mem_image_of_mem _ mem_connectedComponent⟩)

lemma part_at (A : Set Q) (x : A) :
    part A (ConnectedComponents.mk x) = Subtype.val '' connectedComponent x := by
  have eq : (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} : Set A) =
      connectedComponent x := Set.ext fun _ => ConnectedComponents.coe_eq_coe'
  rw [part,eq]

lemma lift_at {T : Set P} [LocallyConnectedSpace (q ⁻¹' T)]
    (ho : IsOpenMap q) (hp : IsProperMap q) (x : q ⁻¹' T) :
    q '' part (q ⁻¹' T) (ConnectedComponents.mk x) =
      part T (ConnectedComponents.mk (T.restrictPreimage q x)) := by
  have eq := component_image (hp.restrictPreimage T).continuous (ho.restrictPreimage T)
    (hp.isClosedMap.restrictPreimage T) x
  rw [part_at,part_at,← eq,image_image,image_image]
  rfl

lemma full_image {A : Set Q} {T : Set P} [LocallyConnectedSpace A] (pre : A = q ⁻¹' T)
    (ho : IsOpenMap q) (hp : IsProperMap q) (hs : Function.Surjective q) :
    range (fun j => q '' part A j) = range (part T) := by
  subst A
  ext S
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe j
    exact ⟨_,(lift_at ho hp x).symm⟩
  rintro ⟨j,rfl⟩
  obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe j
  obtain ⟨u,hu⟩ := hs y.val
  let x : q ⁻¹' T := ⟨u,show q u ∈ T from hu.symm ▸ y.property⟩
  have eq : T.restrictPreimage q x = y := Subtype.ext hu
  exact ⟨_,(lift_at ho hp x).trans (by rw [eq])⟩

end Presentations

end
end StructureCompetition.Intrinsic
