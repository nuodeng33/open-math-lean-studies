module

public import LogRank.AdjoinPlusOrder

/-! Rectangular Gram domination at an arbitrary squared operator price. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NimbusRoot

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {U : Matrix I J ℝ} {V : Matrix I L ℝ} {F : Matrix I I ℝ} {R c : ℝ}

theorem preimage (hc : 0 ≤ c) (hd : ∀ x, test Vᵀ x ≤ c * test Uᵀ x) :
    ∃ B : Matrix J L ℝ, U*B = V ∧ Cost B c := by
  have hh (x) : test Vᵀ x ≤ test (√c • U)ᵀ x := by
    rw [transpose_smul,test_scale,sq_sqrt hc]
    exact hd x
  obtain ⟨D,hD,he⟩ := AdjoinPlus.factor_of_test hh
  refine ⟨√c • D,by rw [Matrix.mul_smul,← Matrix.smul_mul,← he],?_⟩
  intro x
  rw [smul_mulVec,en_factor,sq_sqrt hc]
  exact mul_le_mul_of_nonneg_left (hD x) hc

theorem covariance {C : Matrix J L ℝ} (he : V = U*C) (hb : Cost C c) (hc : 0 ≤ c)
    (x : I → ℝ) : test Vᵀ x ≤ c * test Uᵀ x := by
  rw [he,transpose_mul,test,← mulVec_mulVec]
  exact hb.transp hc _

theorem shrink_trace (hf : Shrink U (R^2)⁻¹ F) :
    F.trace ≤ R^2 * Angle.mass U := by
  have hh := (AdjoinPlus.shrink_cap hf).trace_nonneg
  rw [trace_sub,sub_nonneg] at hh
  exact hh.trans_eq (adv_mass_smul U R)

theorem shrink_upper (hf : Shrink U (R^2)⁻¹ F) (x : I → ℝ) :
    x ⬝ᵥ F *ᵥ x ≤ R^2 * test Uᵀ x := by
  rw [← test_scale,← transpose_smul,test_cov,transpose_transpose]
  exact Mica.dot_mono (AdjoinPlus.shrink_cap hf) _

theorem shrink_one (hf : Shrink U (R^2)⁻¹ F) (x : I → ℝ) :
    x ⬝ᵥ F *ᵥ x ≤ x ⬝ᵥ x := by
  simpa only [one_mulVec] using Mica.dot_mono (Mica.shrink_neg hf) x

end LogRank.NimbusRoot
