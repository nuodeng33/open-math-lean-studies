module

public import LogRank.NimbusRootBase

/-! The positive root of the mean of two soft filters. No commutation is needed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NimbusRoot

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {U : Matrix I J ℝ} {V : Matrix I L ℝ} {F G : Matrix I I ℝ} {R₀ R₁ c : ℝ}

theorem shared_half (hf : Shrink U (R₀^2)⁻¹ F) (hg : Shrink V (R₁^2)⁻¹ G)
    (hc : 0 ≤ c) (hd : ∀ x, test Vᵀ x ≤ c * test Uᵀ x) :
    ∃ (A : Matrix I I ℝ) (B : Matrix J I ℝ), F+G = (2:ℝ) • (A*Aᵀ) ∧
      A.PosSemidef ∧ Contractive A ∧ U*B = A ∧ Cost B ((R₀^2 + R₁^2*c)/2) ∧
      Angle.mass A ≤ (R₀^2 * Angle.mass U + R₁^2 * Angle.mass V)/2 := by
  have hp := (Mica.shrink_pos hf).add (Mica.shrink_pos hg)
  obtain ⟨A,ha,he⟩ := Angle.root_exists (hp.smul (show (0:ℝ) ≤ 1/2 by norm_num))
  have hA : A*Aᵀ = (1/2:ℝ) • (F+G) := by rw [Angle.sym ha,he]
  have hx (x : I → ℝ) : test Aᵀ x = (x ⬝ᵥ F *ᵥ x + x ⬝ᵥ G *ᵥ x)/2 := by
    rw [test_cov,transpose_transpose,hA,smul_mulVec,dotProduct_smul,smul_eq_mul,
      add_mulVec,dotProduct_add]
    ring
  have hh (x : I → ℝ) : test Aᵀ x ≤ (R₀^2 + R₁^2*c)/2 * test Uᵀ x := by
    rw [hx]
    have h₂ := (shrink_upper hg x).trans (mul_le_mul_of_nonneg_left (hd x) (sq_nonneg _))
    linarith only [h₂,shrink_upper hf x]
  obtain ⟨B,hb,hcost⟩ := preimage (by positivity) hh
  refine ⟨A,B,?_,ha,?_,hb,hcost,?_⟩
  · rw [hA,smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul]
  · have hs : Contractive Aᵀ := by
      intro x
      rw [hx]
      linarith only [shrink_one hf x,shrink_one hg x]
    simpa only [transpose_transpose] using hs.trans
  rw [Angle.mass,hA,trace_smul,smul_eq_mul,trace_add]
  linarith only [shrink_trace hf,shrink_trace hg]

end LogRank.NimbusRoot
