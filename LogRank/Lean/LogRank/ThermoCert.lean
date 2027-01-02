module

public import LogRank.AurigaBase

/-! Rotated and direct word prices with independent diagonal weights. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Thermo

open Real Finset Square Square.Fast Square.Fast.Brook
open scoped Classical
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V]
    {d h m : ℕ} {C : ℝ} {q : FieldOf I}
    {T : Matrix I (V × Tape I h) ℝ} {ρ g : I → ℝ} {κ : V → ℝ}

def Cert (M : Matrix I (I × I) ℝ) (w ρ κ : I → ℝ) : Prop :=
  ∀ (h : ℕ), 1 ≤ h → ∀ (u v : I → ℝ) (z : Tape I h → ℝ) (U V W : ℝ),
    0 ≤ U → 0 ≤ V → 0 ≤ W →
    (∀ i, |u i| ≤ U) → (∀ i, |v i| ≤ V) → (∀ x, |z x| ≤ W) →
    Cost (Auriga.scaled (invChain M w h) u v z) ((2^12*8^h*U*V*W)^2) ∧
      Turns (Auriga.scaled (invChain M w h) u v z) ρ κ ((2^12*8^h*U*V*W)^2)

end LogRank.Thermo
