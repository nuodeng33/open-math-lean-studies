module

public import LogRank.PulseWitness

/-! Coherent response to independent labels, after restricting only the given population. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Pulse

open Finset Real Matrix Jet Moment
open scoped Classical
variable {K g d e r t u m : ℕ}

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {C : Matrix H H ℝ} {D : Matrix L L ℝ} {Q : Matrix Z (H × L) ℝ}
    {B : Y → Matrix H L ℝ} {z : Y → Z → ℝ} {U V : Finset Y} {a : ℝ}
    {F : Y → Matrix H (Fin m) ℝ} {G : Y → Matrix L (Fin m) ℝ} {ρ : Y → ℝ}

/-- No rank or linearity condition on the frame lists is required.
The two labels in the conclusion are independent on the same nonempty subset. -/
theorem coherent (h : Budget d e g K) (hm : 0 < m) (hm' : m ≤ K^3000)
    (ha : 0 < a) (hlo : 1 ≤ (K:ℝ)^1210*a) (hhi : a ≤ 2)
    (hH : Fintype.card H ≤ K^e) (hZ : Fintype.card Z ≤ K^e)
    (hU : U.Nonempty) (hQ : Contractive Q) (hC : Contractive C) (hD : Contractive D)
    (hz : ∀ i ∈ U, z i ⬝ᵥ z i ≤ 1)
    (he : ∀ i ∈ U, flat (B i) = Qᵀ *ᵥ z i)
    (hF : ∀ i ∈ U, Angle.mass (F i) = 1) (hG : ∀ i ∈ U, Angle.mass (G i) = 1)
    (hρ : ∀ i ∈ U, a/2 ≤ ρ i)
    (haction : ∀ i ∈ U, (C * B i * Dᵀ)ᵀ * F i = ρ i • G i)
    (hshort : ∀ i ∈ U, opLE (C * B i * Dᵀ) (2 * ρ i)) :
    ∃ V ⊆ U, V.Nonempty ∧ log ((U.card:ℝ)/V.card) ≤ (K:ℝ)^27000 ∧
      a^2/(K:ℝ)^8 ≤ avg V (fun i => avg V (fun j =>
        test Q (flat (Cᵀ * F i * (Dᵀ * G j)ᵀ)))) := by
  obtain ⟨t,p⟩ := price h hm hm' ha hlo hhi
  obtain ⟨V,hs,hn,hc,hv⟩ :=
    lifted h p hm hm' ha hH hZ hU hQ hC hD hz he hF hG hρ haction hshort
  refine ⟨V,hs,hn,hc,p.strength.trans ?_⟩
  simp only [joined_test,Fintype.card_fin,avg_mul] at hv
  exact (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg m)).trans_eq
    (mul_inv_cancel_left₀ (by positivity) _)

end LogRank.Pulse
