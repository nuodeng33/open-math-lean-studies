module

public import LogRank.PrismLiftSeparate

/-! Operator tails for the product of two lists in arbitrary finite physical dimensions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PrismLift

open Finset Real Matrix Jet Moment
open scoped Classical
variable {K e q m : ℕ}

variable {H L Z I Y : Type} [Fintype H] [Fintype L] [Fintype Z] [Fintype I]
    {Q : Matrix Z (H × L) ℝ} {U : Finset Y}

open Module
variable {R : Y → Matrix H I ℝ} {B : Y → Matrix H L ℝ} {z : Y → Z → ℝ}

theorem transfer (hx : Excluded K e U) (hK : 0 < K)
    (he : 2*q+2400 ≤ e) (hU : U.Nonempty) (hQ : Contractive Q)
    (hRr : listRank (fun i => flat (R i)) ≤ K^q)
    (hBr : listRank (fun i => flat (B i)) ≤ K^q)
    (hR : ∀ i ∈ U, Angle.mass (R i) ≤ 1) (hz : ∀ i ∈ U, z i ⬝ᵥ z i ≤ 1)
    (hb : ∀ i ∈ U, flat (B i) = Qᵀ *ᵥ z i)
    (htail : ∀ w : L → ℝ, w ⬝ᵥ w = 1 →
      (∑ i ∈ U, if 4/(K:ℝ)^4000 < probe Q (R i) w then (1:ℝ) else 0)
        ≤ (U.card:ℝ) * exp (-(K:ℝ)^200000)) :
    (∑ i ∈ U, if ¬ opLE ((R i)ᵀ * B i) (2/(K:ℝ)^1200) then (1:ℝ) else 0)
        < (U.card:ℝ) * exp (-(K:ℝ)^6000) := by
  rw [two_mul] at he
  exact transfer_separate hx hK he hU hQ hRr hBr hR hz hb htail

end LogRank.PrismLift
