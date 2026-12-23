module

public import StructureCompetition.Intrinsic.ChartRealization

/-! The positive-layer theorem for any marked open restriction and the exact robust marking. -/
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

def PositiveModel (e : P → E) (f : P → Y) (M : Set P) (L : Set Y)
    (c : HeightRule P ι) (k : ℕ) :=
  Realizes e f M L c k ∧ EquivOver e c k M ∅ (c.positive k)

structure FullModel (e : P → E) (f : P → Y) (c : HeightRule P ι) (k : ℕ) : Prop where
  minimum : AttainsProper e f c k
  least : Minimizes e f (c.project k)
  positive : EquivOver e c k (stableCore f) ∅ (c.positive k)
  robust : EquivOver e c k (stableCore f) (robustLocus f) (robustLocus (f ∘ c.project k))
  stable : EquivOver e c k (stableCore f) (stableCore f) (stableCore (f ∘ c.project k))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y] [NormedSpace ℝ Y] in
lemma AttainsProper.robust_criterion {c : HeightRule P ι} {k : ℕ}
    (a : AttainsProper e f c k) (z : c.space k) :
    z ∈ robustLocus (f ∘ c.project k) ↔ c.project k z ∈ stableCore f ∧
      (0 < c.height k z ∨ c.project k z ∈ robustLocus f) := by
  constructor
  · intro h
    refine ⟨a.image.subset ⟨z,h,rfl⟩,?_⟩
    rcases a.robust.subset h with hp|⟨x,hx,rfl⟩
    · exact Or.inl hp
    exact Or.inr hx
  rintro ⟨_,h⟩
  apply a.robust.symm.subset
  rcases c.zero_or_positive k z with he|hp
  · rcases h with pos|hr
    · exact Or.inl pos
    exact Or.inr ⟨_,hr,he.symm⟩
  exact Or.inl hp

namespace BalancedChart
variable {V : Type} [Fintype V] [PartialOrder V] {R : Set P}

theorem positive_models (d : BalancedChart e M R V) (he : IsEmbedding e)
    (hg : Semi (fun z => z ∈ Diagram e f)) (hm : Semi (fun x => x ∈ e '' M))
    (ht : Semi (fun y => y ∈ L)) (hL : IsClosed L)
    (hc : ContinuousOn f M) (maps : MapsTo f M L)
    (hp : ∀ x ∈ M, ∀ U ∈ 𝓝 x, f '' (U ∩ M) ∈ 𝓝[L] (f x)) :
    ∃ (ι : Type) (_ : Finite ι) (c : HeightRule P ι) (N : ℕ), 0 < N ∧
      ∀ k ≥ N, PositiveModel e f M L c k := by
  obtain ⟨g⟩ := has_guard d.closed d.definable
  obtain ⟨N,hN,h⟩ := d.realizations g he hg hm ht hL hc maps hp
  exact ⟨Label d.good,inferInstance,d.heightRule g,N,hN,fun k hk =>
    ⟨h k hk,d.positive_equivalence g he hm (hN.trans_le hk) (h k hk).image⟩⟩

end BalancedChart

end
end StructureCompetition.Intrinsic
