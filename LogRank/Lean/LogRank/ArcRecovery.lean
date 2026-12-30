module

public import LogRank.ArcInverse
public import LogRank.ArcCap

/-! Close the weighted recovery input with the proved spectral inversion. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s n m j N : ℕ}
    {f v : Coef Z d} {t r δ η X A ρ : ℝ} {L u ξ : ℝ} {P : Op Z d}


theorem weighted_inverse : Grade.ArcCap.Inverse := by
  intro Z inst d k f v η ξ P L
  exact inverse (f:=f) (v:=v) (η:=η) (ξ:=ξ) (P:=P) (k:=k) (L:=L)

end LogRank.Square.Fast.Arc
