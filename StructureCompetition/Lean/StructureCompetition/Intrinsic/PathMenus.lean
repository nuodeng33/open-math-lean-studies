module

public import StructureCompetition.Intrinsic.Hitting

/-! A path for each pair of computations implies the original lower bound for every compatible strategy. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Presentations
open RealProjection SemiGeometry Contact
variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {q : Q → P}
  {X : Type} [PseudoMetricSpace X] {f : P → X}

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {e : P → E} {g : P → Y}

theorem confined [Nonempty P] (he : IsEmbedding e)
    (hg : Semi (fun z => z ∈ Diagram e g)) (hc : Continuous g)
    {K : Set Y} (hk : IsCompact K) (hn : K.Nonempty)
    {ι : Type*} [Nonempty ι] (S : ι → Set P) (ne : ∀ i, (S i).Nonempty)
    (join : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, JoinedIn (robustLocus g) x y) :
    (∀ j ≥ 1, W_R g K j ≤ W (fun i => g '' S i) K j) ∧
      (closure (⋃ i, g '' S i) = closure (range g) →
       W_inf (fun i => g '' S i) K = W_inf_R g K ∧
       ∀ j ≥ 1, W_R g K j - W_inf_R g K ≤
         W (fun i => g '' S i) K j - W_inf (fun i => g '' S i) K) := by
  apply maximal_strategies he hc hg hk hn S ne
  intro i
  obtain ⟨x,hx⟩ := ne i
  have h : x ∈ robustLocus g := by
    obtain ⟨γ,hγ⟩ := join i x hx x hx
    simpa using hγ 0
  obtain ⟨j,hj⟩ := connected_subset_robustLocus_subset_component g
    (isPathConnected_pathComponentIn h).isConnected pathComponentIn_subset
  exact ⟨j,fun y hy => subset_closure (hj (join i x hx y hy))⟩

end Presentations

end
end StructureCompetition.Intrinsic
