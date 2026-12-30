module

public import LogRank.BrookAct
public import LogRank.BrookBand
public import LogRank.BrookRates

/-! Interface for the degree-preserving term and the positive-degree error. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate


/-- A fixed lower bound on the ratio of the physical scale to the degree scale. -/
def fireConstant : ℝ := 2^6400

theorem fireConstant_pos : 0 < fireConstant :=
  pow_pos (by norm_num) _

variable {Z : Type} [Fintype Z] {D : ℕ}

/-- Interface for the two estimates on the differential operator, at one instant. -/
structure FireEstimate (u : Coef Z D) (d : ℕ) (L : ℝ) (N : ℕ) (t : ℝ) : Prop where
  remainder : ∀ {Y : FieldOf (Key Z D)} {H : Key Z D → FieldOf (Key Z D)},
    Within d Y → (∀ i, Within (d-1) (H i)) →
    let w := fun i => W (bandTime (N+1)) (band u N i) t
    let V₀ := fun i => V (band u N i) t
    let b₀ := fun i => b (band u N i) t
    let g₀ := fun i => g (band u N i) t
    |bracket d Y (fire (changeProduct (Q u)) d w (nozzle (√(d:ℝ)*L) V₀) V₀
      (fun i => ((√(b₀ i) : ℝ):ℂ) • H i) -
      raiseOne (fun i => (V₀ i:ℂ) • (((√(b₀ i) : ℝ):ℂ) • H i)))| ≤
      ((2:ℝ)^160)⁻¹ * √(sqMean d Y + load d g₀ Y) * √(vsq d H)
  le : ∀ {Y : FieldOf (Key Z D)} {H : Key Z D → FieldOf (Key Z D)},
    Within d Y → (∀ i, Within (d-1) (H i)) →
    let w := fun i => W (bandTime (N+1)) (band u N i) t
    let V₀ := fun i => V (band u N i) t
    let b₀ := fun i => b (band u N i) t
    let g₀ := fun i => g (band u N i) t
    |bracket d Y (fire (changeProduct (Q u)) d w (nozzle (√(d:ℝ)*L) V₀) V₀
      (fun i => ((√(b₀ i) : ℝ):ℂ) • H i))| ≤
      4 * √(sqMean d Y + load d g₀ Y) * √(vsq d H)

end LogRank.Square.Fast.Brook
