module

public import RankCompetition.BranchCover

/-!
A divergent robust branch determines one stable component before a new presentation is chosen. Every semialgebraic presentation has a robust component mapping into it on which the divergence persists.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition StructureCompetition.SemiGeometry Set Filter Topology MeasureTheory
open scoped ENNReal

namespace RankCompetition.Transport

variable {P Q X Y : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y]
    {f : P → Y} {e : P → X} {q : Q → P} {R : Set P}
    {μ : Measure Y} {w : Y → ℝ≥0∞}

theorem persists (he : IsEmbedding e) (hf : Continuous f)
    (h : RealProjection.Semi (fun z => z ∈ Diagram e f))
    (ho : IsOpen R) (hr : R ⊆ robustLocus f)
    {c : ConnectedComponents (stableCore f)} (hc : R ⊆ stableComponentSet f c)
    (ht : (∫⁻ y in closure (f '' R), w y ∂μ) = ⊤)
    (hp : Presents e q) :
    ∃ u : ConnectedComponents (robustLocus (f ∘ q)),
      IsOpen (componentSet (f ∘ q) u) ∧ IsPathConnected (componentSet (f ∘ q) u) ∧
      q '' componentSet (f ∘ q) u ⊆ stableComponentSet f c ∧
      (∫⁻ y in portion f q R u, w y ∂μ) = ⊤ := by
  obtain ⟨hq,hs,_,_,ha,hg⟩ := hp
  have hh := diagram_comp he.injective h hg
  have hd := pulls_dense he hs (dense_robust ha (he.continuous.comp hq) hg)
  have := robust_finite ha hh
  obtain ⟨u,hu,hu'⟩ := some_portion (cover he hf hq hs hd ho hr) ht
  have hu'' := robust_component ha hh u
  exact ⟨u,hu''.1,hu''.2,trapped hq hs hc hu,hu'⟩

theorem fixed_component (he : IsEmbedding e) (hf : Continuous f)
    (h : RealProjection.Semi (fun z => z ∈ Diagram e f))
    (ho : IsOpen R) (hc : IsConnected R) (hr : R ⊆ robustLocus f)
    (ht : (∫⁻ y in closure (f '' R), w y ∂μ) = ⊤) :
    ∃ c : ConnectedComponents (stableCore f), R ⊆ stableComponentSet f c ∧
      ∀ (Z : Type*) [TopologicalSpace Z] (π : Z → P), Presents e π →
      ∃ u : ConnectedComponents (robustLocus (f ∘ π)),
        IsOpen (componentSet (f ∘ π) u) ∧ IsPathConnected (componentSet (f ∘ π) u) ∧
        π '' componentSet (f ∘ π) u ⊆ stableComponentSet f c ∧
        (∫⁻ y in portion f π R u, w y ∂μ) = ⊤ := by
  obtain ⟨c,hs,_⟩ := connected_subset_stableCore_subset_component f hc
    (hr.trans (robustLocus_subset_stableCore f))
  exact ⟨c,hs,fun _ _ _ hp => persists he hf h ho hr hs ht hp⟩

end RankCompetition.Transport
