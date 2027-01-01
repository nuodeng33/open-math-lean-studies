module

public import LogRank.AimPrepare

/-! Use the low-dimensional lift of the later matrix list to bound the test mass. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Aim

open Finset Real Matrix Jet Moment
open scoped Classical
variable {d e r t : ℕ}

variable {H L I Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {A : Y → Matrix H I ℝ}
    {U V : Finset Y}
variable {T : Finset Y} {R : Matrix H H ℝ}

theorem crossed_contraction_rank (A : Y → Matrix H I ℝ) (v : Y → H → ℝ) (hr : r ≤ t^e)
    (hR : Frost.Scale d e t) (hT : T.Nonempty) (_hA : ∀ i, Angle.mass (A i) ≤ 1)
    (hspan : listRank (fun i => flat (A i)) ≤ r)
    (hv : ∀ i, v i ⬝ᵥ v i = 1) (hvr : listRank v ≤ r) :
    ∃ U ⊆ T, ∃ R : Matrix H H ℝ, U.Nonempty ∧ Angle.mass R ≤ 1 ∧
      log ((T.card:ℝ) / U.card) ≤ (t:ℝ)^(4*d+16) * log ((r:ℝ) + 1) ∧
      ∀ (L K : Type) [Fintype L] [Fintype K],
      ∀ (Q : Matrix K (H × L) ℝ) (S : Matrix L I ℝ), Contractive Q → Contractive S →
      ∀ b : Y → K → ℝ, (∀ i ∈ U, b i ⬝ᵥ b i ≤ 1) →
      (∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i) →
      (∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q R w ≤ ((t:ℝ)^(2*d+30))⁻¹) →
      U.card ≤ 2 * (small U A v S ((t^d:ℕ):ℝ)⁻¹).card := by
  obtain ⟨U,hs,R,h,hf,hc⟩ := prepare v hR hT hv hvr
  refine ⟨U,hs,R,h.1,hf.budget,hc,?_⟩
  intro L K _ _ Q S hQ _ b hb he hp
  obtain ⟨c,hrc,hbc,hec⟩ := rank_preimage A Q S b he
  obtain ⟨D,hD,hDt,hDm,hfix⟩ := rank_project c
  have hm : Angle.mass (D * Q) ≤ r := (adv_mass_right hQ D).trans
    (hDm.trans_le (by exact_mod_cast hrc.trans hspan))
  refine good_half hr hR h hv hvr (dim_compose hD hQ) hm
    (b := c) (fun i hi => (hbc i hi).trans (hb i hi)) ?_ ?_
  · intro i hi
    rw [hec i hi,transpose_mul,hDt,← mulVec_mulVec,hfix]
  intro w hw
  have hh := (dim_probe Q R w hD).trans (hp w hw)
  rw [hf.measured (D*Q) w] at hh
  simpa only [column_probe] using hh

end LogRank.Aim
