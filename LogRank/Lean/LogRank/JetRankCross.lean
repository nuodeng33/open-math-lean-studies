module

public import LogRank.JetRankRegular

/-! Crossed contraction with rank control instead of an ambient dimension hypothesis. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable {Y H I L K : Type} [Fintype H] [Fintype I] [Fintype L] [Fintype K]
  {A : Y → Matrix H I ℝ} {R : Matrix H H ℝ} {U : Finset Y} {n r : ℕ}
  {Q : Matrix K (H × L) ℝ} {S : Matrix L I ℝ} {b : Y → K → ℝ}

theorem rank_good_half (hd : RankRoom r n) (h : Prepared ((n:ℝ)^64) A U R)
    (hQ : Contractive Q) (hS : Contractive S) (hb : ∀ i ∈ U, b i ⬝ᵥ b i ≤ 1)
    (hr : listRank b ≤ r) (he : ∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i)
    (hp : ∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q R w ≤ ((n:ℝ)^64)⁻¹) :
    U.card ≤ 2 * (small U A S (n:ℝ)⁻¹).card := by
  obtain ⟨D,hD,hs,hm,hf⟩ := rank_project b
  have hq := dim_compose hD hQ
  have ht : Angle.mass (D * Q) ≤ r :=
    (adv_mass_right hQ D).trans (hm.trans_le (by exact_mod_cast hr))
  have he' (i) (hi : i ∈ U) : flat (A i * Sᵀ) = (D * Q)ᵀ *ᵥ b i := by
    rw [he i hi,transpose_mul,hs,← mulVec_mulVec,hf]
  have hp' (w : L → ℝ) (hw : w ⬝ᵥ w = 1) :
      probe (D * Q) R w ≤ ((n:ℝ)^64)⁻¹ :=
    (dim_probe Q R w hD).trans (hp w hw)
  have hn : 0 < n := lt_of_lt_of_le (by decide) hd.1
  rcases h.cross (by positivity : 0 < (n:ℝ)⁻¹) hq hS hb he' hp' with
    hh | ⟨V,_,hu,⟨C⟩⟩
  · exact hh
  have hv : V.Nonempty := Finset.card_pos.mp (by have := h.nonempty.card_pos; omega)
  exact (no_witness_rank hd hv hq ht C).elim

end LogRank.Jet
