module

public import StructureCompetition.Intrinsic.FixedModel

/-! All three semialgebraic homotopy equivalences relative to one arbitrary target. -/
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
open Marked
namespace Relative

structure FixedHomotopy (e : P → E) (f : P → Y) (L : Set Y) (M : Set P)
    (c : HeightRule P ι) (k : ℕ) : Prop where
  model : FixedModel e f L M c k
  positive : EquivOver e c k M ∅ (c.positive k)
  robust : EquivOver e c k M (Robust f L) (Robust (f ∘ c.project k) L)
  largest : EquivOver e c k M M (c.project k ⁻¹' M)

theorem homotopy_of_chart {V : Type} [Fintype V] [PartialOrder V]
    (d : BalancedChart e M (Robust f L) V) (he : IsEmbedding e)
    (hg : Semi (fun z => z ∈ Diagram e f)) (hc : Continuous f)
    (ht : Semi (fun y => y ∈ L)) (hL : IsClosed L) (hf : MapsTo f univ L)
    (hm : Semi (fun x => x ∈ e '' M)) (hr : Semi (fun x => x ∈ e '' Robust f L))
    (h : Largest f L M) :
    ∃ (ι : Type) (_ : Finite ι) (c : HeightRule P ι) (N : ℕ), 0 < N ∧
      ∀ k ≥ N, FixedHomotopy e f L M c k := by
  obtain ⟨g⟩ := has_guard d.closed d.definable
  obtain ⟨N,hN,r⟩ := d.realizations g he hg hm ht hL hc.continuousOn
    (fun x _ => hf (mem_univ x)) h.1
  refine ⟨Label d.good,inferInstance,d.heightRule g,N,hN,fun k le => ?_⟩
  have ok := r k le
  have hk := hN.trans_le le
  exact ⟨fixed_model h ok,d.positive_equivalence g he hm hk ok.image,
    d.intermediate_equivalence g he hm hr d.preserves_robust hk
      (robust_test h ok.active ok.domain),
    d.intermediate_equivalence g he hm hm d.preserves_full hk
      (fun _ => ⟨fun x => ⟨x,Or.inr x⟩,fun x => x.1⟩)⟩

end Relative

end
end StructureCompetition.Intrinsic
