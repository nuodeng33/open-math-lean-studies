module

public import LogRank.PrismLiftCombine
public import LogRank.PrismLiftRestriction

/-! For a fixed right subspace the compressed test inherits all exceptional set estimates. -/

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
variable {J N : Type} [Fintype J] [Fintype N] {R : Y → Matrix H I ℝ}
    {W : Angle.Functions L} {P : Angle.Frame W}
    {D : Matrix N (J × Fin (finrank ℝ W)) ℝ} {x : Y → J → ℝ}

theorem tail
    (hv : ∀ i w, test D (tens (x i) w) = probe Q (R i) (P.B *ᵥ w))
    (ht : ∀ w : L → ℝ, w ⬝ᵥ w = 1 →
      (∑ i ∈ U, if 4/(K:ℝ)^4000 < probe Q (R i) w then (1:ℝ) else 0)
        ≤ (U.card:ℝ) * exp (-(K:ℝ)^200000))
    (w : Fin (finrank ℝ W) → ℝ) (hw : w ⬝ᵥ w = 1) :
    (∑ i ∈ U, if 4/(K:ℝ)^4000 < test D (tens (x i) w) then (1:ℝ) else 0)
        ≤ (U.card:ℝ) * exp (-(K:ℝ)^200000) := by
  have h : (P.B *ᵥ w) ⬝ᵥ (P.B *ᵥ w) ≤ 1 := (dim_frame_basis P w).trans_eq hw
  simp_rw [hv,← vector_value]
  exact right_tail (by positivity) (by positivity)
    (fun y hy => by simpa only [vector_value] using ht y hy) h

theorem recover
    {B : Matrix H L ℝ} {z : Z → ℝ} {i : Y}
    (hv : ∀ w, test D (tens (x i) w) = probe Q (R i) (P.B *ᵥ w))
    (hr : Angle.mass (R i) ≤ 1)
    (he : flat B = Qᵀ *ᵥ z) (hz : z ⬝ᵥ z ≤ 1)
    (hl : ∀ w : L → ℝ, test B (w-P.op *ᵥ w) ≤ 1/(K:ℝ)^2400 * (w ⬝ᵥ w))
    (h : ¬ PaneFlow.Bad K D (x i)) :
    opLE ((R i)ᵀ * B) (2/(K:ℝ)^1200) := by
  refine combine hr he hz hl ?_
  intro w hw
  rw [← hv]
  exact right_ball (by positivity) (fun y hy => le_of_not_gt fun hn => h ⟨y,hy,hn⟩) hw

end LogRank.PrismLift
