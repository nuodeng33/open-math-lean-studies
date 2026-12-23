module

public import StructureCompetition.SemiGeometry.Dense

/-! Compatible barycentric coordinates for the source and two marked subsets. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

open RealProjection SemiGeometry

namespace Marked
variable {V : Type} [Fintype V] [PartialOrder V]

def support (x : V → ℝ) : Set V := {i | 0 < x i}

def normalized (x : V → ℝ) := (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

def stratum (K : Set (V → ℝ)) (S : Set V) :=
  {x ∈ K | ∃ i ∈ S, IsGreatest (support x) i}

end Marked

structure BalancedChart {P E : Type} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : P → E) (M R : Set P) (V : Type) [Fintype V] [PartialOrder V] where
  b : P → (V → ℝ)
  embedding : IsEmbedding b
  graph : Semi (fun z => z ∈ Diagram e b)
  K : Set (V → ℝ)
  closed : IsClosed K
  definable : Semi (fun z => z ∈ K)
  simplex : ∀ x ∈ K, Marked.normalized x
  chain : ∀ x ∈ K, ∀ i ∈ Marked.support x, ∀ j ∈ Marked.support x, i ≤ j ∨ j ≤ i
  faces : ∀ x ∈ K, ∀ y, Marked.normalized y → Marked.support y ⊆ Marked.support x → y ∈ K
  source : Set V
  good : Set V
  robust : Set V
  source_eq : Set.range b = Marked.stratum K source
  good_eq : b '' M = Marked.stratum K good
  robust_eq : b '' R = Marked.stratum K robust

end
end StructureCompetition.Intrinsic
