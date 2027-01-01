module

public import LogRank.FacetFlowExclude

/-! From fixed right probes to a uniform operator bound at exponent three fifths. The ranks of the lists replace all restrictions on the physical dimensions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FacetFlow

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {I J H L Z Y : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype L] [Fintype Z]
    {U V T : Finset Y} {k s a m : ℝ}


open Jet

variable {K d e q g : ℕ} {Q : Matrix Z (H × L) ℝ}
variable {R : Y → Matrix H I ℝ} {B : Y → Matrix H L ℝ} {z : Y → Z → ℝ}

theorem lists {r : ℕ} (hK : 2^256 ≤ K) (hscale : e^8 ≤ K) (h : Pulse.Budget d e g K)
    (he : q+r+2400 ≤ e) (hU : U.Nonempty) (hQ : Contractive Q)
    (hRr : listRank (fun i => flat (R i)) ≤ K^q)
    (hBr : listRank (fun i => flat (B i)) ≤ K^r)
    (hR : ∀ i ∈ U, Angle.mass (R i) ≤ 1) (hz : ∀ i ∈ U, z i ⬝ᵥ z i ≤ 1)
    (hb : ∀ i ∈ U, flat (B i) = Qᵀ *ᵥ z i)
    (htail : ∀ w : L → ℝ, w ⬝ᵥ w = 1 →
      (∑ i ∈ U, if 4/(K:ℝ)^4000 < probe Q (R i) w then (1:ℝ) else 0)
        ≤ (U.card:ℝ) * exp (-(K:ℝ)^200000)) :
    (∑ i ∈ U, if ¬ opLE ((R i)ᵀ * B i) (2/(K:ℝ)^1200) then (1:ℝ) else 0)
        < (U.card:ℝ) * exp (-(K:ℝ)^6000) := by
  exact PrismLift.transfer_separate (exclude hK hscale h U) h.pos he hU hQ hRr hBr hR hz hb htail

end LogRank.FacetFlow
