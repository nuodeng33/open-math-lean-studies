module

public import LogRank.CrossProbe

/-! Uniform tail condition at a given effective dimension, with a separate exceptional set for each fixed test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Canopy

open Finset Real
open scoped Classical
open Matrix Moment
variable {H J X Y Z : Type} [Fintype H] [Fintype J] [Fintype Z]
    {U V : Finset X} {T W : Finset Y} {K : ℕ} {c R δ L : ℝ}


structure ThinCloud (K : ℕ) (R : ℝ) (U : Finset X) (x : X → H → ℝ) : Prop where
  nonempty : U.Nonempty
  unit : ∀ i ∈ U, x i ⬝ᵥ x i ≤ 1
  tail : ∀ {J : Type} [Fintype J] (A : Matrix J H ℝ), Contractive A →
    Angle.mass A ≤ R / (K:ℝ)^4000 →
    (∑ i ∈ U, if 4/(K:ℝ)^4000 < test A (x i) then (1 : ℝ) else 0)
        ≤ (U.card:ℝ) * exp (-(K:ℝ)^200000)

end LogRank.Canopy
