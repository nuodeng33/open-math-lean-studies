module

public import StructureCompetition.Triangulation.FixedTarget

/-! STABLE-CORE §1. Extended distance to the inverse fiber, with the empty fiber at infinity. -/
@[expose] public section
namespace StructureCompetition.Triangulation
open Set Filter Topology RealProjection SemiGeometry Intrinsic.Marked
noncomputable section
open scoped Classical

variable {P E Y : Type} [TopologicalSpace P] [PseudoEMetricSpace E] [TopologicalSpace Y]
  {e : P → E}

def inverseDistance (e : P → E) (f : P → Y) (S : Set P) (p : P) (y : Y) :=
  Metric.infEDist (e p) (e '' (S ∩ f ⁻¹' {y}))

omit [TopologicalSpace P] [TopologicalSpace Y] in
lemma inverseDistance_empty (f : P → Y) (S : Set P) (p : P) (y : Y)
    (h : y ∉ f '' S) : inverseDistance e f S p y = ⊤ := by
  have none : S ∩ f ⁻¹' {y} = ∅ :=
    Set.eq_empty_of_forall_notMem fun q hq => h ⟨q,hq.1,hq.2⟩
  rw [inverseDistance,none,image_empty,Metric.infEDist_empty]

lemma limits_in_fiber (he : IsEmbedding e) (f : P → Y) (L : Set Y) (S : Set P) (p : P) :
    (∀ U ∈ 𝓝 p, f '' (U ∩ S) ∈ 𝓝[L] (f p)) ↔
    Tendsto (inverseDistance e f S p) (𝓝[L] (f p)) (𝓝 0) := by
  constructor
  · intro h
    refine tendsto_order.mpr ⟨fun _ hl => (ENNReal.not_lt_zero hl).elim,?_⟩
    intro δ hd
    have hh : Metric.eball (e p) δ ∈ 𝓝 (e p) :=
      EMetric.mem_nhds_iff.mpr ⟨δ,hd,Subset.rfl⟩
    have hit := h _ (he.continuous.continuousAt.preimage_mem_nhds hh)
    filter_upwards [hit] with _ hy
    obtain ⟨q,⟨hq,hS⟩,rfl⟩ := hy
    exact Metric.infEDist_lt_iff.mpr ⟨e q,⟨q,⟨hS,rfl⟩,rfl⟩,by rw [edist_comm];exact hq⟩
  intro lim U hu
  rw [he.toIsInducing.nhds_eq_comap,mem_comap] at hu
  obtain ⟨V,hv,incl⟩ := hu
  obtain ⟨δ,hd,sub⟩ := EMetric.mem_nhds_iff.mp hv
  have hit := (tendsto_order.mp lim).2 δ hd
  refine mem_of_superset hit ?_
  intro y hy
  obtain ⟨_,⟨q,⟨hq,heq⟩,rfl⟩,near⟩ := Metric.infEDist_lt_iff.mp
    (show Metric.infEDist (e p) (e '' (S ∩ f ⁻¹' {y})) < δ from hy)
  rw [edist_comm] at near
  exact ⟨q,⟨incl (sub near),hq⟩,heq⟩

theorem glaeser_distance (he : IsEmbedding e) (f : P → Y) (S : Set P) (p : P) :
    p ∈ glaeserStep f S ↔ p ∈ S ∧
      Tendsto (inverseDistance e f S p) (𝓝[closure (range f)] (f p)) (𝓝 0) := by
  rw [mem_glaeserStep_iff,limits_in_fiber he]

end
end StructureCompetition.Triangulation
