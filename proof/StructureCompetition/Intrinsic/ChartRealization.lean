module

public import StructureCompetition.Intrinsic.OriginalPresentation

/-! The proper realization above a marked complex and the positive-layer homotopy equivalence. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace BalancedChart
open Marked RealProjection SemiGeometry Geometric
open scoped Classical
variable {P E V : Type} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype V] [PartialOrder V] {e : P → E} {M R : Set P} (d : BalancedChart e M R V)

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ Y] {f : P → Y} {L : Set Y}

theorem realizations (g : Guard d.K) (he : IsEmbedding e)
    (hg : Semi (fun z => z ∈ Diagram e f)) (hm : Semi (fun x => x ∈ e '' M))
    (ht : Semi (fun y => y ∈ L)) (hL : IsClosed L)
    (hc : ContinuousOn f M) (maps : MapsTo f M L)
    (hp : ∀ x ∈ M, ∀ U ∈ 𝓝 x, f '' (U ∩ M) ∈ 𝓝[L] (f x)) :
    ∃ N : ℕ, 0 < N ∧ ∀ k ≥ N, Realizes e f M L (d.heightRule g) k := by
  have eq := (rule_domain g d.good d.simplex d.chain).trans d.good_eq.symm
  obtain ⟨N,hN,h⟩ := realize_by_rule d.embedding (rule_definable _ _) eq
    (d.graph_forward he hg) (d.marked_image he hm) ht hL hc maps hp
  exact ⟨N,hN,fun k hk => d.original_model (h k hk)⟩

theorem intermediate_equivalence (g : Guard d.K) (he : IsEmbedding e)
    (hm : Semi (fun x => x ∈ e '' M)) {S : Set P} (hs : Semi (fun x => x ∈ e '' S))
    (hp : d.Preserves S) {k : ℕ} (hk : 0 < k)
    {A : Set ((d.heightRule g).space k)}
    (crit : ∀ z, z ∈ A ↔ (d.heightRule g).project k z ∈ M ∧
      (0 < (d.heightRule g).height k z ∨ (d.heightRule g).project k z ∈ S)) :
    EquivOver e (d.heightRule g) k M S A := by
  have w := region_of_rule d.embedding (rule_definable g d.good) rfl
    (d.marked_image he hm) (d.marked_image he hs) crit
  exact d.switch_equivalence w he (d.region_equivalence (d.compatible g hk) w hp)

theorem positive_equivalence (g : Guard d.K) (he : IsEmbedding e)
    (hm : Semi (fun x => x ∈ e '' M)) {k : ℕ} (hk : 0 < k)
    (image : (d.heightRule g).project k '' (d.heightRule g).positive k = M) :
    EquivOver e (d.heightRule g) k M ∅ ((d.heightRule g).positive k) := by
  have hs : Semi (fun x => x ∈ e '' (∅ : Set P)) := by
    rw [image_empty]
    exact Semi.const False
  exact d.intermediate_equivalence g he hm hs d.preserves_empty hk
    (fun z => ⟨fun h => ⟨image.subset ⟨z,h,rfl⟩,Or.inl h⟩,
      fun h => h.2.resolve_right (notMem_empty _)⟩)

end BalancedChart

end
end StructureCompetition.Intrinsic
