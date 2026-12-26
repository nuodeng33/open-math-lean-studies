module
public import AdaptiveComponents
public import CoordinateTransfer
public import StructureCompetition.SemiGeometry.Dense
public import StructureCompetition.SemiGeometry.Presentations
@[expose] public section
namespace StructureCompetition.ChapterEight
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
variable {Y : Type*} [PseudoMetricSpace Y]
/-- The density needed for a retained parameter is proved from an arbitrary semialgebraic
presentation, not assumed as a new requirement on the presentation. -/
theorem presentation_robust_dense (e : P ≃ₜ E) (q : Q → P) (hq : SemiGeometry.Presents e q) :
    Dense (q '' robustLocus q) := by
  obtain ⟨hc,hs,n,a,ha,hh⟩ := hq
  apply dense_robust_uncoord q hs e
  apply dense_iff_closure_eq.mpr
  rw [SemiGeometry.dense_robust ha (e.continuous.comp hc) hh,
    (e.surjective.comp hs).range_eq, closure_univ]

theorem retained_matrix_policy_transfer [Nonempty P] (e : P ≃ₜ E) (f : P → Y) (q : Q → P)
    (hf : Continuous f) (hq : SemiGeometry.Presents e q)
    (T : Finset (ConnectedComponents (robustLocus f)))
    (hT : range f ⊆ ⋃ c ∈ T, closure (f '' componentSet f c)) (K : Set Y) :
    W_inf_R (f ∘ q) K = W_inf_target f K ∧
    W_inf_M (f ∘ q) K = W_inf_target f K ∧
    Nonempty (ConnectedComponents (robustLocus (f ∘ q))) ∧
    Nonempty (ConnectedComponents (stableCore (f ∘ q))) := by
  have hR := presentation_robust_dense e q hq
  have hF := dense_of_component_cover f T hT
  have ha := adaptive_component_errors f q hf hq.1 hq.2.1 hR hF K
  exact ⟨ha.1,ha.2,upstairs_nonempty f q hf hq.1 hq.2.1 hR hF⟩
end StructureCompetition.ChapterEight
