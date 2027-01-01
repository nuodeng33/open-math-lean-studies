module

public import LogRank.FacetFlowDrain

/-! A single quadratic estimate pays for the loss against a fixed input. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FacetFlow

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {I J H L Z Y : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype L] [Fintype Z]
    {U V T : Finset Y} {k s a m : ℝ}


theorem paired_loss (u v : J → ℝ) (ha : 0 < a) :
    u ⬝ᵥ v ≤ (u ⬝ᵥ u) / a + a * (v ⬝ᵥ v) := by
  have h := en_nn (u - a • v)
  rw [en_sub] at h
  simp only [en,smul_dotProduct,dotProduct_smul,smul_eq_mul] at h
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [mul_add,mul_div_cancel₀ _ ha.ne']
  nlinarith only [h,Angle.nn u,mul_nonneg (sq_nonneg a) (Angle.nn v)]

theorem drain_signal {P : Matrix I J ℝ} (hp : Contractive P) (Q : Matrix Z I ℝ)
    (z : Z → ℝ) (v : I → ℝ) (ha : 0 < a) :
    z ⬝ᵥ Q *ᵥ v ≤ z ⬝ᵥ (Q * drain P) *ᵥ v +
      ((test Qᵀ z - test (Q * drain P)ᵀ z) / a + a * test Pᵀ v) := by
  have hd := drain_test hp Q z
  have h := (paired_loss (Pᵀ *ᵥ (Qᵀ *ᵥ z)) (Pᵀ *ᵥ v) ha).trans
    (add_le_add_left (div_le_div_of_nonneg_right
      (show test Pᵀ (Qᵀ *ᵥ z) ≤ test Qᵀ z - test (Q * drain P)ᵀ z by linarith only [hd])
      ha.le) _)
  rw [← mulVec_mulVec,drained,mulVec_sub,dotProduct_sub,
    adjoint _ z (P *ᵥ _),adjoint P]
  unfold test at h ⊢
  linarith only [h]

end LogRank.FacetFlow
