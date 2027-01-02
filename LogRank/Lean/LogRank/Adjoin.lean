module

public import LogRank.AdjoinFilter

/-! Two-copy square measurements with independent cutoff parameters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Adjoin

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev

variable {Z I : Type} [Fintype Z] [Fintype I]
    {d h K s : ℕ} {g u : Coef Z h} {P F G : Op Z h}
    {V : Matrix (Key Z h) I ℝ} {ρ ε δ α R₀ R₁ μ η : ℝ}

def price (K d h s : ℕ) (ρ ε δ R₀ R₁ μ η : ℝ) :=
  pairPrice K d h s ρ ε δ (R₀/2) ((R₀^2)^2 * Flint.prior h)
    ((R₁/2)^2 * μ) (η * (R₁/2))

theorem observe (hf : Shrink (kernel u) (R₀^2)⁻¹ F) (hg : Shrink V (R₁^2)⁻¹ G)
    (ht : Jade.Target P ε u) (ho : Fold.Screen K d s ρ ε δ α g u P)
    (hz : ∀ i, V (Jet.empty Z h) i = 0) (hm : Angle.mass V ≤ μ)
    (hv : Cost (down Z h * V - P * (down Z h * V)) (η^2)) :
    α^(2*s) * en (read (fromCols (down Z h * F) (down Z h * G)) (concat g g) s) ≤
      price K d h s ρ ε δ R₀ R₁ μ η := by
  obtain ⟨he,hb,hM⟩ := factor hf
  obtain ⟨hz',hn,hv'⟩ := posterior hg hz hm hv
  exact pair ht ho hf.short hg.short he hb
    (hM.trans (mul_le_mul_of_nonneg_left (Flint.prior_le ht.small) (sq_nonneg _))) hz' hn hv'

theorem every (ht : Jade.Target P ε u)
    (hs : ∀ s, 1 ≤ s → s ≤ h → Fold.Screen K d s ρ ε δ α g u P)
    (hR : 0 < R₀) :
    ∃ F : Op Z h, Shrink (kernel u) (R₀^2)⁻¹ F ∧
      ∀ (J : Type) [Fintype J] (V : Matrix (Key Z h) J ℝ) (R₁ μ η : ℝ),
        0 < R₁ → (∀ i, V (Jet.empty Z h) i = 0) → Angle.mass V ≤ μ →
        Cost (down Z h * V - P * (down Z h * V)) (η^2) →
        ∃ G : Op Z h, Shrink V (R₁^2)⁻¹ G ∧ ∀ s, 1 ≤ s → s ≤ h →
          α^(2*s) * en (read (fromCols (down Z h * F) (down Z h * G)) (concat g g) s) ≤
            price K d h s ρ ε δ R₀ R₁ μ η := by
  obtain ⟨A,ha⟩ := shrink_exists (kernel u) (inv_pos.mpr (sq_pos_of_pos hR))
  refine ⟨A,ha,?_⟩
  intro J _ V R μ η hr hz hm hv
  obtain ⟨B,hb⟩ := shrink_exists V (inv_pos.mpr (sq_pos_of_pos hr))
  exact ⟨B,hb,fun _ hi hj => observe ha hb ht (hs _ hi hj) hz hm hv⟩

end LogRank.Adjoin
