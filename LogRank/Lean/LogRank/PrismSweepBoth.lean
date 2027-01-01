module

public import LogRank.PrismSweepPopulation
public import LogRank.PrismSweepFrame
public import LogRank.PrismSweepTail
public import LogRank.PrismSweepQuarter

/-! Apply the ordinary matching obstruction and the directed transfer to one compressed detector. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PrismSweep

open Finset Real Matrix Jet Moment
open scoped Classical
variable {K e q r d p t : ℕ}

variable {H I J L Z Y : Type} [Fintype H] [Fintype I] [Fintype J] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {U V T : Finset Y}
    {A : Y → Matrix H I ℝ} {R : Y → Matrix H J ℝ}

theorem simultaneous (h : Room K e q r d p t) (hx : PrismLift.Excluded K e U)
    (hR : ∀ i, Angle.mass (R i) ≤ 1)
    (har : listRank (fun i => flat (A i)) ≤ r) (hrr : listRank (fun i => flat (R i)) ≤ r)
    (h₁ : Regular ((t:ℝ)^(4*d+8)) (fun i => flat (A i)) U)
    (h₂ : Regular ((K:ℝ)^210000) (fun i => flat (R i)) U)
    {C : Matrix H H ℝ} (hC : ProbeFrame (fun i => joined (A i) (R i)) U C)
    (hQ : Contractive Q) (hS : Contractive S) (hm : Angle.mass Q ≤ r)
    {b : Y → Z → ℝ} (hb : ∀ i ∈ U, b i ⬝ᵥ b i ≤ 1)
    (he : ∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i)
    (hp : ∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q C w ≤ ((t:ℝ)^(4*d+30))⁻¹ / 4) :
    U.card ≤ 4 * (both U A R S K d t).card := by
  have hh (w : L → ℝ) (hw : w ⬝ᵥ w = 1) := split_frame hC (hp w hw)
  apply quarter h.large
  · rcases Frost.choose h.room h₁ hQ hS hb he (fun w hw => (hh w hw).1) with
      hgood|⟨V,hV,⟨W⟩⟩
    · exact hgood
    exact (Frost.impossible h.scale h.first hV hQ hm W).elim
  exact PrismLift.transfer hx h.pos h.directed h₂.1 hQ
    (hrr.trans h.second) ((listRank_post A S).trans (har.trans h.second))
    (fun i _ => hR i) hb he (fun w hw => fixed_tail h h₂ hQ hw (hh w hw).2)

end LogRank.PrismSweep
