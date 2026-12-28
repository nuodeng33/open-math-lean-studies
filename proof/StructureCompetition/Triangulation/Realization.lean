module

public import StructureCompetition.Triangulation.Definitions

/-! Finite simplicial models with support or maximal-vertex membership tests. -/
@[expose] public section
namespace StructureCompetition.Triangulation
open Set Filter Topology RealProjection SemiGeometry Intrinsic.Marked
noncomputable section
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type}

structure Realization (A : I → Set E) (V : Type) [Fintype V] where
  K : Set (V → ℝ)
  compact : IsCompact K
  definable : Semi (fun x => x ∈ K)
  simplex : ∀ x ∈ K, normalized x
  faces : ∀ x ∈ K, ∀ y, normalized y → support y ⊆ support x → y ∈ K
  g : (V → ℝ) → E
  continuous : ContinuousOn g K
  graph : Semi (fun z : (V → ℝ) × E => z.1 ∈ K ∧ g z.1 = z.2)
  inj : InjOn g K
  cover : ∀ i, A i ⊆ g '' K
  same : ∀ x ∈ K, ∀ y ∈ K, support x = support y → ∀ i, g x ∈ A i ↔ g y ∈ A i

structure FlagRealization (A : I → Set E) (V : Type) [Fintype V] [PartialOrder V]
    extends Realization A V where
  chain : ∀ x ∈ K, ∀ i ∈ support x, ∀ j ∈ support x, i ≤ j ∨ j ≤ i
  greatest : ∀ x ∈ K, ∃ i, IsGreatest (support x) i
  marked : ∀ x ∈ K, ∀ y ∈ K, ∀ i, IsGreatest (support x) i → IsGreatest (support y) i →
    ∀ a, g x ∈ A a ↔ g y ∈ A a

def CanMark (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ∀ {I : Type} [Fintype I] (A : I → Set E), (∀ i, Bornology.IsBounded (A i)) →
    (∀ i, Semi (fun x => x ∈ A i)) →
    ∃ (V : Type) (_ : Fintype V) (_ : PartialOrder V), Nonempty (FlagRealization A V)

end
end StructureCompetition.Triangulation
