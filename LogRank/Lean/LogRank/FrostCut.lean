module

public import LogRank.FrostRankList

/-! Truncating the chosen probe does not require a bound on the ambient axes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frost

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d p t a e r : ℕ}

variable {H L I Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {A : Y → Matrix H I ℝ}
    {U V : Finset Y}
variable {T : Finset Y}

open MatchScale (cutWidth cutScale cut_width_pos cut_rank_charge)

theorem crossed_contraction_cut (A : Y → Matrix H I ℝ) (hr : r ≤ t^e)
    (hR₀ : Scale d e t) (hT : T.Nonempty) (hA : ∀ i, Angle.mass (A i) ≤ 1)
    (hspan : listRank (fun i => flat (A i)) ≤ r) :
    ∃ U ⊆ T, ∃ R : Matrix H (Fin (cutWidth r d t)) ℝ,
      U.Nonempty ∧ Angle.mass R ≤ 1 ∧
      log ((T.card:ℝ) / U.card) ≤ (t:ℝ)^(4*d+8) * log ((r:ℝ) + 1) ∧
      ∀ (L K : Type) [Fintype L] [Fintype K],
      ∀ (Q : Matrix K (H × L) ℝ) (S : Matrix L I ℝ), Contractive Q → Contractive S →
      ∀ b : Y → K → ℝ, (∀ i ∈ U, b i ⬝ᵥ b i ≤ 1) →
      (∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i) →
      (∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q R w ≤ ((cutScale d t)^2)⁻¹) →
      U.card ≤ 2 * (small U A S ((t^d:ℕ):ℝ)⁻¹).card := by
  have hn' := hR₀.pos
  obtain ⟨U,hs,C,hu,hC,hc,hcross⟩ := crossed_contraction_rank A hr hR₀ hT hA hspan
  obtain ⟨R,W,hg,hR,hW⟩ := cut_rank_right C (cut_width_pos r d hn') hC
  refine ⟨U,hs,R,hu,hR,hc,?_⟩
  intro L K _ _ Q S hQ hS b hb he hp
  obtain ⟨c,hrc,hbc,hec⟩ := rank_preimage A Q S b he
  obtain ⟨D,hD,hDt,hDm,hfix⟩ := rank_project c
  have hm : Angle.mass D ≤ r := hDm.trans_le (by exact_mod_cast hrc.trans hspan)
  refine hcross L K (D*Q) S (dim_compose hD hQ) hS c (fun i hi => (hbc i hi).trans
    (hb i hi)) ?_ ?_
  · intro i hi
    rw [hec i hi,transpose_mul,hDt,← mulVec_mulVec,hfix]
  intro w hw
  apply (cut_rank_estimate (by positivity) hg hW hQ hD hw).trans
  exact (add_le_add (hp w hw) (mul_le_mul_of_nonneg_left hm (by positivity))).trans
    (cut_rank_charge r d hn')

end LogRank.Frost
