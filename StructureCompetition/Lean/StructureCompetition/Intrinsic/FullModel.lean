module

public import StructureCompetition.Intrinsic.PositiveModel

/-! From one compatible chart to the proper simultaneous minimum and all three semialgebraic homotopy equivalences. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

open RealProjection SemiGeometry
variable {P ι : Type} [TopologicalSpace P] {E Y : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {e : P → E} {f : P → Y}
  {M : Set P} {L : Set Y}
open Geometric Marked

variable {V : Type} [Fintype V] [PartialOrder V]

theorem BalancedChart.full_models
    (d : BalancedChart e (stableCore f) (robustLocus f) V) (he : IsEmbedding e)
    (hg : Semi (fun z => z ∈ Diagram e f)) (hc : Continuous f) :
    ∃ (ι : Type) (_ : Finite ι) (c : HeightRule P ι) (N : ℕ), 0 < N ∧
      ∀ k ≥ N, FullModel e f c k := by
  obtain ⟨g⟩ := has_guard d.closed d.definable
  have hm := stable_semi he hg
  have hr := semi_robust he hg
  have push : ∀ x ∈ stableCore f, ∀ U ∈ 𝓝 x,
      f '' (U ∩ stableCore f) ∈ 𝓝[closure (range f)] (f x) :=
    fun x hx => ((mem_glaeserStep_iff f (stableCore f) x).mp
      ((glaeserStep_stableCore f).symm ▸ hx)).2
  obtain ⟨N,hN,h⟩ := d.realizations g he hg hm (semi_target e f hg)
    isClosed_closure hc.continuousOn (fun _ _ => subset_closure (mem_range_self _)) push
  refine ⟨Label d.good,inferInstance,d.heightRule g,N,hN,fun k le => ?_⟩
  have a := (h k le).attains
  have hk := hN.trans_le le
  refine ⟨a,a.minimum he hg hc,d.positive_equivalence g he hm hk (h k le).image,
    d.intermediate_equivalence g he hm hr d.preserves_robust hk a.robust_criterion,?_⟩
  rw [a.core]
  exact d.intermediate_equivalence g he hm hm d.preserves_full hk
    (fun _ => ⟨fun h => ⟨h,Or.inr h⟩,fun h => h.1⟩)

end
end StructureCompetition.Intrinsic
