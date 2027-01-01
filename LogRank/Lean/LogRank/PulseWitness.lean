module

public import LogRank.PulsePick
public import LogRank.PulseRetain
public import LogRank.PulseFrame

/-! Bind the two normalized frames to the one-sided matching obstruction. -/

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

theorem lifted (h : Budget d e g K) (p : Price d e t K m a)
    (hm : 0 < m) (hm' : m ≤ K^3000) (ha : 0 < a)
    (hH : Fintype.card H ≤ K^e) (hZ : Fintype.card Z ≤ K^e)
    (hU : U.Nonempty) (hQ : Contractive Q) (hC : Contractive C) (hD : Contractive D)
    (hz : ∀ i ∈ U, z i ⬝ᵥ z i ≤ 1)
    (he : ∀ i ∈ U, flat (B i) = Qᵀ *ᵥ z i)
    (hF : ∀ i ∈ U, Angle.mass (F i) = 1) (hG : ∀ i ∈ U, Angle.mass (G i) = 1)
    (hρ : ∀ i ∈ U, a/2 ≤ ρ i)
    (haction : ∀ i ∈ U, (C * B i * Dᵀ)ᵀ * F i = ρ i • G i)
    (hshort : ∀ i ∈ U, opLE (C * B i * Dᵀ) (2 * ρ i)) :
    ∃ V ⊆ U, V.Nonempty ∧ log ((U.card:ℝ)/V.card) ≤ (K:ℝ)^27000 ∧
      ((t:ℝ)^(2*d+30))⁻¹ / 2 ≤ avg V (fun i => avg V (fun j =>
        test (joined (compressed Q C D) (Fin m)) (tens (flat (F i)) (flat (G j))))) := by
  have hdim : Fintype.card (H × Fin m) ≤ K^(e+3000) := by
    rw [Fintype.card_prod,Fintype.card_fin,pow_add]
    exact Nat.mul_le_mul hH hm'
  have hdim' : Fintype.card Z ≤ K^(e+3000) := hZ.trans
    (pow_le_pow_right₀ (show 1 ≤ K from h.pos) (Nat.le_add_right _ _))
  have hm₀ : 0 < Fintype.card (Fin m) := by rwa [Fintype.card_fin]
  have hp (i : Y) (hi : i ∈ U) : 0 < ρ i := (half_pos ha).trans_le (hρ i hi)
  refine retain h p.frost p.thirty p.large p.rank hdim hdim' hU
    (joined_short (compressed_short hQ hC hD) hm₀)
    (v := fun i => flat (F i)) (w := fun i => flat (G i))
    (B := fun i => (ρ i)⁻¹ • stack (C * B i * Dᵀ) (Fin m))
    (c := fun i => (√(Fintype.card (Fin m):ℝ) / ρ i) • z i) ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun i hi => (flat_mass (F i)).trans (hF i hi)
  · exact fun i hi => (flat_mass (G i)).trans (hG i hi)
  · exact fun i hi => stack_action (haction i hi) (hp i hi)
  · exact fun i hi => stack_short (hshort i hi) (hp i hi)
  · intro i hi
    exact joined_cost (hz i hi) ha (hρ i hi) (by rw [Fintype.card_fin]; exact p.cost)
  exact fun i hi => joined_lift (compressed_adj (he i hi) C D) hm₀ (ρ i)

end LogRank.Pulse
