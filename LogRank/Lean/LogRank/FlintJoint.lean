module

public import LogRank.FoldEarly

/-! Two independent column spaces in one regularized spectral filter. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Flint

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square
variable {I J H Z : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype Z]
    {U : Matrix I J ℝ} {V : Matrix I H ℝ} {F : Matrix I I ℝ} {R : ℝ}

/-- The soft filter with covariance `U Uᵀ + V Vᵀ` and ridge parameter `1 / R²`. -/
def Joint (U : Matrix I J ℝ) (V : Matrix I H ℝ) (R : ℝ) (F : Matrix I I ℝ) :=
  Shrink (fromCols U V) (R^2)⁻¹ F

theorem exists_joint (U : Matrix I J ℝ) (V : Matrix I H ℝ) (hR : 0 < R) :
    ∃ F, Joint U V R F :=
  shrink_exists _ (inv_pos.mpr (sq_pos_of_pos hR))

def pull (U : Matrix I J ℝ) (R : ℝ) (F : Matrix I I ℝ) :=
  R^2 • (Uᵀ * (1 - F))

theorem Joint.split (h : Joint U V R F) :
    F = U * pull U R F + V * pull V R F := by
  have hx : R^2 ≠ 0 := (inv_pos.mp h.pos).ne'
  have hg : fromCols U V * (fromCols U V)ᵀ = U * Uᵀ + V * Vᵀ := by
    ext i j
    simp [Matrix.mul_apply,Fintype.sum_sum_type]
  have hp : fromCols U V * (fromCols U V)ᵀ * (1-F) = (R^2)⁻¹ • F := by
    apply Matrix.mulVec_injective
    funext v
    rw [← mulVec_mulVec,← mulVec_mulVec,sub_mulVec,one_mulVec,smul_mulVec]
    exact h.normal v
  rw [hg] at hp
  rw [pull,pull,Matrix.mul_smul,Matrix.mul_smul,← smul_add,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.add_mul,hp,smul_smul,mul_inv_cancel₀ hx,one_smul]

theorem Joint.short (h : Joint U V R F) : Contractive F := Shrink.short h

theorem Joint.pull_mass (h : Joint U V R F) (A : Matrix I Z ℝ) :
    Angle.mass (pull A R F) ≤ (R^2)^2 * Angle.mass A := by
  have ht : Contractive (1 - F) := by
    intro v
    change en ((1-F) *ᵥ v) ≤ en v
    rw [sub_mulVec,one_mulVec]
    exact h.drop v
  rw [pull,adv_mass_smul]
  exact mul_le_mul_of_nonneg_left ((adv_mass_right ht _).trans_eq (Angle.mass_trans _))
    (sq_nonneg _)

end LogRank.Flint
