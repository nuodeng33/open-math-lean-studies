module

public import LogRank.MatchScaleContradiction

/-! Principal directions with a pair-dependent decomposition for independent probes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frost

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]

def Split (Q : Matrix Z (H × L) ℝ) (d t : ℕ) (v : H → ℝ) (w : L → ℝ) : Prop :=
  ∃ x y : H → ℝ, v = x+y ∧ en x ≤ 1 ∧ en y ≤ 1/(t:ℝ)^4 ∧
    en (Q *ᵥ Compression.pair x w) ≤ 1/(t:ℝ)^(2*d+12)

structure Witness (Q : Matrix Z (H × L) ℝ) (d t : ℕ) (V : Finset Y) where
  v : V → H → ℝ
  w : V → L → ℝ
  B : V → Matrix H L ℝ
  c : V → Z → ℝ
  left : ∀ i, v i ⬝ᵥ v i = 1
  right : ∀ i, w i ⬝ᵥ w i = 1
  apply_left : ∀ i, B i *ᵥ w i = v i
  apply_right : ∀ i, (B i)ᵀ *ᵥ v i = w i
  short_trans : ∀ i, Contractive (B i)ᵀ
  budget : ∀ i, c i ⬝ᵥ c i ≤ ((t^d:ℕ):ℝ)^2
  lift : ∀ i, flat (B i) = Qᵀ *ᵥ c i
  tail : (∑ i, ∑ j, if ¬ Split Q d t (v i) (w j) then (1:ℝ) else 0)
      ≤ 2 * exp (-(t:ℝ)^(2*d+3)) * (V.card:ℝ)^2

end LogRank.Frost
