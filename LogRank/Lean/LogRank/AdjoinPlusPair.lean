module

public import LogRank.AdjoinPlusBounds

/-! Two independent Gram inequalities suffice for the unscaled measurement. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.AdjoinPlus

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev

variable {Z I J L : Type} [Fintype Z] [Fintype I] [Fintype J] [Fintype L]
    {d h K s : ℕ} {g u : Coef Z h} {P F G : Op Z h}
    {A : Matrix (Key Z h) I ℝ} {V : Matrix (Key Z h) J ℝ} {H : Matrix (Key Z h) L ℝ}
    {ρ ε δ α R₀ R₁ μ η : ℝ}

def price (K d h s : ℕ) (ρ ε δ R₀ R₁ μ η : ℝ) :=
  Adjoin.pairPrice K d h s ρ ε δ (R₀/2) ((R₀^2)^2 * Flint.prior h)
    (R₁^2 * μ) (R₁ * η)

theorem ordered (hf : Shrink (kernel u) (R₀^2)⁻¹ F) (hg : Shrink V (R₁^2)⁻¹ G)
    (ha : (F*Fᵀ-A*Aᵀ).PosSemidef) (hh : (G-H*Hᵀ).PosSemidef)
    (ht : Jade.Target P ε u) (ho : Fold.Screen K d s ρ ε δ α g u P)
    (hz : ∀ i, V (Jet.empty Z h) i = 0) (hm : Angle.mass V ≤ μ)
    (hv : Cost (down Z h * V - P * (down Z h * V)) (η^2)) :
    α^(2*s) * en (read (fromCols (down Z h * A) (down Z h * H)) (concat g g) s) ≤
      price K d h s ρ ε δ R₀ R₁ μ η := by
  obtain ⟨hA,B,he,hb,hM⟩ := original hf ha
  obtain ⟨hH,hz',hn,hv'⟩ := posterior hg hh hz hm hv
  exact Adjoin.pair ht ho hA hH he hb
    (hM.trans (mul_le_mul_of_nonneg_left (Flint.prior_le ht.small) (sq_nonneg _))) hz' hn hv'

theorem observe (hf : Shrink (kernel u) (R₀^2)⁻¹ F) (hg : Shrink V (R₁^2)⁻¹ G)
    (hh : (G-H*Hᵀ).PosSemidef)
    (ht : Jade.Target P ε u) (ho : Fold.Screen K d s ρ ε δ α g u P)
    (hz : ∀ i, V (Jet.empty Z h) i = 0) (hm : Angle.mass V ≤ μ)
    (hv : Cost (down Z h * V - P * (down Z h * V)) (η^2)) :
    α^(2*s) * en (read (fromCols (down Z h * F) (down Z h * H)) (concat g g) s) ≤
      price K d h s ρ ε δ R₀ R₁ μ η :=
  ordered hf hg (by rw [sub_self]; exact PosSemidef.zero) hh ht ho hz hm hv

end LogRank.AdjoinPlus
