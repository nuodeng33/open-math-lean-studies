module

public import LogRank.GlideAimHalf

/-! A common frame for the amplified response using two list ranks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.GlideAim

open Finset Real Matrix Jet Moment
open scoped Classical
variable {d E r t u k : ℕ}

variable {H L I Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {A : Y → Matrix H I ℝ}
    {U V : Finset Y}
variable {T : Finset Y} {R : Matrix H H ℝ}

theorem crossed_contraction_rank (A : Y → Matrix H I ℝ) (v : Y → H → ℝ) (hr : r ≤ u^E)
    (hR : Room d E u t k) (hT : T.Nonempty) (_hA : ∀ i, Angle.mass (A i) ≤ 1)
    (hspan : listRank (fun i => flat (A i)) ≤ r)
    (hv : ∀ i, v i ⬝ᵥ v i = 1) (hvr : listRank v ≤ r) :
    ∃ U ⊆ T, ∃ R : Matrix H H ℝ, U.Nonempty ∧ Angle.mass R ≤ 1 ∧
      log ((T.card:ℝ) / U.card) ≤ (t:ℝ)^(4*d+16) * log ((r:ℝ) + 1) ∧
      ∀ (L K : Type) [Fintype L] [Fintype K],
      ∀ (Q : Matrix K (H × L) ℝ) (S : Matrix L I ℝ), Contractive Q → Contractive S →
      ∀ b : Y → K → ℝ, (∀ i ∈ U, b i ⬝ᵥ b i ≤ 1) →
      (∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i) →
      (∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q R w ≤ ((t:ℝ)^(2*d+30))⁻¹) →
      U.card ≤ 2 * (small U A v S ((t^d:ℕ):ℝ)⁻¹ k).card := by
  obtain ⟨U,hs,R,h,hf,hc⟩ := prepare v hR hT hv hvr
  refine ⟨U,hs,R,h.1,hf.budget,hc,?_⟩
  intro L K _ _ Q S hQ _ b hb he hp
  refine good_half hr hR h hv hvr hQ hspan hb he ?_
  intro w hw
  have hh := hp w hw
  rw [hf.measured Q w] at hh
  simpa only [Aim.column_probe] using hh

end LogRank.GlideAim
