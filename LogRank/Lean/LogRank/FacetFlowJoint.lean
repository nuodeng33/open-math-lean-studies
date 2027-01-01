module

public import LogRank.FacetFlow
public import LogRank.PrismSweep

/-! One supported test controls an ordinary operator norm and a smaller directed response on the same labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FacetFlow

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {I J H L Z Y : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype L] [Fintype Z]
    {U V T : Finset Y} {k s a m : ℝ}


open PrismSweep Jet
variable {K e d g q r : ℕ} {R : Y → Matrix H J ℝ} {A : Y → Matrix H I ℝ}

def base (g d : ℕ) := g^(1000*8*d)

theorem joint_room (h : Pulse.Budget d e g K)
    (he : 2*q+2400 ≤ e) (hr : r ≤ K^q) :
    Room K e q r d (Pulse.index d e) (base g d) := by
  refine ⟨le_trans (by decide) h.large,he,hr,?_,h.frost (by decide : 0 < 1000),?_⟩
  · exact hr.trans ((Nat.pow_le_pow_right h.pos (by omega : q ≤ e+3000)).trans
      (h.match_rank (by decide : 0 < 1000)))
  · have hp := (h.frost (by decide : 0 < 1000)).pos
    apply le_trans _ (Nat.pow_le_pow_right hp (by omega : d*4 ≤ 4*d+30))
    rw [pow_mul _ d 4,h.match_power,← pow_mul]

theorem joint (A : Y → Matrix H I ℝ) (R : Y → Matrix H J ℝ)
    (hK : 2^256 ≤ K) (hs : e^8 ≤ K) (h : Pulse.Budget d e g K)
    (he : 2*q+2400 ≤ e) (hr : r ≤ K^q)
    (hT : T.Nonempty) (hA : ∀ i, Angle.mass (A i) ≤ 1) (hR : ∀ i, Angle.mass (R i) ≤ 1)
    (har : listRank (fun i => flat (A i)) ≤ r) (hrr : listRank (fun i => flat (R i)) ≤ r) :
    ∃ U ⊆ T, ∃ P : Matrix H H ℝ, U.Nonempty ∧ Angle.mass P ≤ 1 ∧
      (∀ i j, j ∉ cutSupport H (width r d (base g d)) → P i j = 0) ∧
      log ((T.card:ℝ) / U.card) ≤ fee K d (base g d) * log (2*(r:ℝ)+1) ∧
      ∀ (L Z : Type) [Fintype L] [Fintype Z],
      ∀ (Q : Matrix Z (H × L) ℝ) (S : Matrix L I ℝ), Contractive Q → Contractive S →
      ∀ b : Y → Z → ℝ, (∀ i ∈ U, b i ⬝ᵥ b i ≤ 1) →
      (∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i) →
      (∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q P w ≤ ((scale d (base g d))^2)⁻¹) →
      U.card ≤ 4 * (U.filter (fun i => opLE (A i * Sᵀ) ((K:ℝ)^1000)⁻¹ ∧
        opLE ((R i)ᵀ * (A i * Sᵀ)) (2/(K:ℝ)^1200))).card := by
  have h₀ := PrismSweep.crossed_contraction_supported A R (joint_room h he hr)
    (exclude hK hs h) hT hA hR har hrr
  simp only [PrismSweep.both,base,h.match_power] at h₀
  simp only [Nat.cast_pow] at h₀
  exact h₀

end LogRank.FacetFlow
