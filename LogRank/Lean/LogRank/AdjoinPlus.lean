module

public import LogRank.AdjoinPlusPair
public import LogRank.AdjoinPlusScalar

/-! Independent posterior clocks and prior contractions at every tested order. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.AdjoinPlus

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev

variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
    {d h K s : ℕ} {g u : Coef Z h} {P F D H : Op Z h}
    {A : Matrix (Key Z h) I ℝ} {V : Matrix (Key Z h) J ℝ}
    {ρ ε δ α R₀ R₁ μ η : ℝ}

theorem observe_clock (hf : Shrink (kernel u) (R₀^2)⁻¹ F) (hR : 0 < R₁)
    (ha : (F*Fᵀ-A*Aᵀ).PosSemidef) (hd : D.PosSemidef) (he : H = D*(1-H))
    (hc : ((R₁ • V)*(R₁ • V)ᵀ - D*Dᵀ).PosSemidef)
    (ht : Jade.Target P ε u) (ho : Fold.Screen K d s ρ ε δ α g u P)
    (hz : ∀ i, V (Jet.empty Z h) i = 0) (hm : Angle.mass V ≤ μ)
    (hv : Cost (down Z h * V - P * (down Z h * V)) (η^2)) :
    α^(2*s) * en (read (fromCols (down Z h * A) (down Z h * H)) (concat g g) s) ≤
      price K d h s ρ ε δ R₀ R₁ μ η := by
  obtain ⟨G,hg⟩ := shrink_exists V (inv_pos.mpr (sq_pos_of_pos hR))
  exact ordered hf hg ha (clock_cap hg hd he hc) ht ho hz hm hv

theorem every (ht : Jade.Target P ε u)
    (hs : ∀ s, 1 ≤ s → s ≤ h → Fold.Screen K d s ρ ε δ α g u P)
    (hR : 0 < R₀) :
    ∃ F : Op Z h, Shrink (kernel u) (R₀^2)⁻¹ F ∧
      ∀ (J : Type) [Fintype J] (V : Matrix (Key Z h) J ℝ) (R₁ μ η : ℝ),
        0 < R₁ → (∀ i, V (Jet.empty Z h) i = 0) → Angle.mass V ≤ μ →
        Cost (down Z h * V - P * (down Z h * V)) (η^2) →
        ∃ G : Op Z h, Shrink V (R₁^2)⁻¹ G ∧
          ∀ (I L : Type) [Fintype I] [Fintype L]
            (A : Matrix (Key Z h) I ℝ) (H : Matrix (Key Z h) L ℝ),
            (F*Fᵀ-A*Aᵀ).PosSemidef → (G-H*Hᵀ).PosSemidef → ∀ s, 1 ≤ s → s ≤ h →
            α^(2*s) * en (read (fromCols (down Z h * A) (down Z h * H)) (concat g g) s) ≤
              price K d h s ρ ε δ R₀ R₁ μ η := by
  obtain ⟨F,hf⟩ := shrink_exists (kernel u) (inv_pos.mpr (sq_pos_of_pos hR))
  refine ⟨F,hf,?_⟩
  intro J _ V R μ η hr hz hm hv
  obtain ⟨G,hg⟩ := shrink_exists V (inv_pos.mpr (sq_pos_of_pos hr))
  refine ⟨G,hg,?_⟩
  intro I L _ _ A H ha hh s hi hj
  exact ordered hf hg ha hh ht (hs _ hi hj) hz hm hv

end LogRank.AdjoinPlus
