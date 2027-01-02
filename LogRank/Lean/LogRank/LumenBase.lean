module

public import LogRank.FrostWitnessBase

/-! An adjustable exceptional-event bound attached to the original Frost witness. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Lumen

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]

def Split (Q : Matrix Z (H × L) ℝ) (d t q : ℕ) (v : H → ℝ) (w : L → ℝ) : Prop :=
  ∃ x y : H → ℝ, v = x+y ∧ en x ≤ 1 ∧ en y ≤ 1/(t:ℝ)^(4*q) ∧
    en (Q *ᵥ Compression.pair x w) ≤ 1/(t:ℝ)^(2*d+12)

def Fast {Q : Matrix Z (H × L) ℝ} {d t : ℕ} {V : Finset Y}
    (C : Frost.Witness Q d t V) (q : ℕ) : Prop :=
  (∑ i, ∑ j, if ¬ Split Q d t q (C.v i) (C.w j) then (1:ℝ) else 0)
      ≤ 2 * exp (-(t:ℝ)^(2*d+2*q+3)) * (V.card:ℝ)^2

def Excludes (r d q t : ℕ) : Prop :=
  ∀ {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {V : Finset Y},
    V.Nonempty → Contractive Q → Angle.mass Q ≤ r →
    ∀ C : Frost.Witness Q d t V, Fast C q → False

end LogRank.Lumen
