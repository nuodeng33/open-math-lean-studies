module

public import LogRank.PrismSweepBoth
public import LogRank.PrismSweepSupport

/-! Choose the population and common covariance frame before the output maps and witnesses. -/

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

theorem prepare (A : Y → Matrix H I ℝ) (R : Y → Matrix H J ℝ)
    (h : Room K e q r d p t) (hx : ∀ U : Finset Y, PrismLift.Excluded K e U)
    (hT : T.Nonempty) (hA : ∀ i, Angle.mass (A i) ≤ 1) (hR : ∀ i, Angle.mass (R i) ≤ 1)
    (har : listRank (fun i => flat (A i)) ≤ r) (hrr : listRank (fun i => flat (R i)) ≤ r) :
    ∃ U ⊆ T, ∃ C : Matrix H H ℝ, U.Nonempty ∧ Angle.mass C ≤ 1 ∧
      log ((T.card:ℝ) / U.card) ≤ fee K d t * log (2*(r:ℝ)+1) ∧
      ∀ (M : Type) [Fintype M] (P : Matrix H M ℝ), Reads C P r d t →
      ∀ (L Z : Type) [Fintype L] [Fintype Z],
      ∀ (Q : Matrix Z (H × L) ℝ) (S : Matrix L I ℝ), Contractive Q → Contractive S →
      ∀ b : Y → Z → ℝ, (∀ i ∈ U, b i ⬝ᵥ b i ≤ 1) →
      (∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i) →
      (∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q P w ≤ ((scale d t)^2)⁻¹) →
      U.card ≤ 4 * (both U A R S K d t).card := by
  obtain ⟨U,hs,hc,h₁,h₂⟩ := population h hT hA hR har hrr
  obtain ⟨C,hC⟩ := frame_for h₁.1 (fun i => joined_short (hA i) (hR i))
  refine ⟨U,hs,C,h₁.1,hC.budget,hc,?_⟩
  intro M _ P hP L Z _ _ Q S hQ hS b hb he hp
  obtain ⟨c,hrc,hbc,hec⟩ := rank_preimage A Q S b he
  obtain ⟨D,hD,hDt,hDm,hfix⟩ := rank_project c
  have hm : Angle.mass D ≤ r := hDm.trans_le (Nat.cast_le.mpr (hrc.trans har))
  refine simultaneous h (hx U) hR har hrr h₁ h₂ hC (dim_compose hD hQ) hS
    ((adv_mass_right hQ D).trans hm) (b := c) (fun i hi => (hbc i hi).trans (hb i hi)) ?_ ?_
  · intro i hi
    rw [hec i hi,transpose_mul,hDt,← mulVec_mulVec,hfix]
  exact fun w hw => hP hQ hD hm w hw (hp w hw)

end LogRank.PrismSweep
