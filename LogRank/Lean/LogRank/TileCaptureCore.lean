module

public import LogRank.TileChoose

/-! An affine dimension estimate for lists in a Euclidean ball. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Finset Real
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n j k m : ℕ} {X Y G : Type} {L P : Submodule ℤ E} {x : X → E}

/-- The loss is paid in initial dimensions. The final dimension is
controlled by the squared radius, even if several labels coincide. -/
def Capture : Prop :=
  ∀ {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {x : X → E} {S : Finset X} {R β : ℝ},
    Weak (grid x S) → S.Nonempty → 0 < R → (∀ i ∈ S, ‖x i‖ ≤ R) →
    0 < β → β ≤ 1 →
    ∃ T : Finset X, T ⊆ S ∧ T.Nonempty ∧
      log S.card - log T.card ≤ 4*β*(dim (grid x S) : ℝ) ∧
      β*(dim (grid x T) : ℝ) ≤ (2:ℝ)^36*R^2

end LogRank.Tile
