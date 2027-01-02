module

public import LogRank.NimbusRootMean

/-! One contraction and one common preimage for both filters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NimbusRoot

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev

variable {I J L Z : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype Z]
    {h : ℕ} {R₀ R₁ c M μ : ℝ}

theorem shared {U : Matrix I J ℝ} {V : Matrix I L ℝ} {C : Matrix J L ℝ}
    {F G : Matrix I I ℝ}
    (hf : Shrink U (R₀^2)⁻¹ F) (hg : Shrink V (R₁^2)⁻¹ G)
    (he : V = U*C) (hb : Cost C c) (hc : 0 ≤ c)
    (hu : Angle.mass U ≤ M) (hv : Angle.mass V ≤ μ) :
    ∃ (A : Matrix I I ℝ) (B : Matrix J I ℝ), F+G = (2:ℝ) • (A*Aᵀ) ∧
      Contractive A ∧ U*B = A ∧ Cost B (R₀^2 + R₁^2*c) ∧
      Angle.mass A ≤ R₀^2 * M + R₁^2 * μ := by
  obtain ⟨A,B,ha,_,hs,hb',hcost,hm⟩ := shared_half hf hg hc (covariance he hb hc)
  refine ⟨A,B,ha,hs,hb',hcost.weaken (half_le_self (by positivity)),?_⟩
  have hn : 0 ≤ R₀^2*Angle.mass U + R₁^2*Angle.mass V :=
    add_nonneg (mul_nonneg (sq_nonneg _) (Angle.mass_nn _))
      (mul_nonneg (sq_nonneg _) (Angle.mass_nn _))
  exact (hm.trans (half_le_self hn)).trans (add_le_add
    (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) (mul_le_mul_of_nonneg_left hv (sq_nonneg _)))

theorem combined {u : Coef Z h} {F G : Op Z h} {V C : Matrix (Key Z h) L ℝ}
    (hf : Shrink (kernel u) (R₀^2)⁻¹ F) (hg : Shrink V (R₁^2)⁻¹ G)
    (he : V = kernel u * C) (hb : Cost C c) (hc : 0 ≤ c)
    (hu : en u ≤ 1) (hv : Angle.mass V ≤ μ) :
    ∃ A B : Op Z h, F+G = (2:ℝ) • (A*Aᵀ) ∧
      Contractive A ∧ kernel u * B = A ∧ Cost B (R₀^2 + R₁^2*c) ∧
      Angle.mass A ≤ R₀^2 * Flint.prior h + R₁^2 * μ :=
  shared hf hg he hb hc (Flint.prior_le hu) hv

end LogRank.NimbusRoot
