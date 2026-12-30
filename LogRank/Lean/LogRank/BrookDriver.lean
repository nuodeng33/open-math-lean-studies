module

public import LogRank.BrookDriverBudget
public import LogRank.BrookFireBase

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Equiv Finset Matrix Jet Compression Real
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {D d k j N : ℕ} {u : Coef Z D} {t L : ℝ}
    {P : FieldOf (Key Z D)}

/-- Energy production for a single field in the rotated basis. -/
theorem FireEstimate.driver_lower (he : FireEstimate u d L N t)
    (hd : 1 ≤ d) (hf : Within j P) (hj : j ≤ d) :
    let w := fun i => W (bandTime (N+1)) (band u N i) t
    let V₀ := fun i => V (band u N i) t
    let b₀ := fun i => b (band u N i) t
    let a₀ := fun i => v (band u N i) t
    let g₀ := fun i => g (band u N i) t
    let M := changeProduct (Q u)
    let r := √(d:ℝ) * L
    load d g₀ P - (sqMean d P + load d g₀ P) / 2^140 ≤
      bracket d P (driver M d r w V₀ b₀ a₀ P) := by
  have hp := hf.mono hj
  exact Driver.lower hp hd (fun _ => (b_pos _ _).le) (fun _ => V_lower _ _)
    (fun _ => b_le_g _ _) rfl (he.remainder hp (Driver.input_within _ _ hp))

/-- Energy production for the square with the same scalar constants as the peak bound. -/
theorem FireEstimate.square_lower (he : FireEstimate u d L N t)
    (hd : 1 ≤ d) (hf : Within k P) (hk : k+k ≤ d) :
    let w := fun i => W (bandTime (N+1)) (band u N i) t
    let V₀ := fun i => V (band u N i) t
    let b₀ := fun i => b (band u N i) t
    let a₀ := fun i => v (band u N i) t
    let g₀ := fun i => g (band u N i) t
    let M := changeProduct (Q u)
    let r := √(d:ℝ) * L
    load d g₀ (P*P) - sqMean d (P*P)/1000000 ≤
      4 * bracket d (P*P) (P * driver M d r w V₀ b₀ a₀ P) := by
  exact Driver.square hf hd hk (fun _ => (g_pos _ _).le)
    (fun _ h => he.driver_lower hd h le_rfl)

end LogRank.Square.Fast.Brook
