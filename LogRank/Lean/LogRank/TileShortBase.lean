module

public import LogRank.TileDual

/-! Normalized volumes of integral vectors in a real coordinate subspace. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Matrix Finset
open scoped Classical
variable {n k t : ℕ} {X : Type} [Fintype X]

def integral (v : EuclideanSpace ℝ X) : Prop :=
  ∀ i, ∃ z : ℤ, v i = z

def width (V : Submodule ℝ (EuclideanSpace ℝ X)) (l : ℝ) : Prop :=
  ∀ {t : ℕ} (u : Fin t → EuclideanSpace ℝ X), LinearIndependent ℝ u →
    (∀ i, u i ∈ V) → (∀ i, integral (u i)) → l^t ≤ mass u

end LogRank.Tile
