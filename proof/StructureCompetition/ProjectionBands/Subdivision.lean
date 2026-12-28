module

public import StructureCompetition.Intrinsic.BalancedChart

/-! A geometric subdivision with labels recording the original open faces. -/
@[expose] public section
namespace StructureCompetition.ProjectionBands
open Set RealProjection Intrinsic.Marked
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

structure Subdivision (K : Set (V → ℝ)) where
  L : Set (Finset V → ℝ)
  closed : IsClosed L
  definable : Semi (fun z => z ∈ L)
  simplex : ∀ x ∈ L, normalized x
  chain : ∀ x ∈ L, ∀ i ∈ support x, ∀ j ∈ support x, i ≤ j ∨ j ≤ i
  faces : ∀ x ∈ L, ∀ y, normalized y → support y ⊆ support x → y ∈ L
  g : (Finset V → ℝ) → (V → ℝ)
  continuous : Continuous g
  poly : PMap g
  bijOn : BijOn g L K
  greatest : ∀ l ∈ L, ∃ σ : Finset V,
    IsGreatest (support l) σ ∧ support (g l) = (↑σ : Set V)

end
end StructureCompetition.ProjectionBands
