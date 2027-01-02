module

public import LogRank.FlintJoint

/-! The two right factors share the sharp squared operator allowance R²/4. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Flint

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square
variable {I J H Z : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype Z]
    {U : Matrix I J ℝ} {V : Matrix I H ℝ} {F : Matrix I I ℝ} {R : ℝ}

private theorem adjoint_sum (U : Matrix I J ℝ) (V : Matrix I H ℝ) (x : I → ℝ) :
    en ((fromCols U V)ᵀ *ᵥ x) = en (Uᵀ *ᵥ x) + en (Vᵀ *ᵥ x) := by
  simp [en_sum,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]

theorem Joint.pair (h : Joint U V R F) (v : I → ℝ) :
    en (pull U R F *ᵥ v) + en (pull V R F *ᵥ v) ≤ (R/2)^2 * en v := by
  have hx : R^2 ≠ 0 := (inv_pos.mp h.pos).ne'
  have ha := h.basic v (v-F *ᵥ v)
  rw [← en,adjoint_sum] at ha
  have ht : (v-F *ᵥ v) ⬝ᵥ (F *ᵥ v) ≤ en v/4 := by
    have hl := en_nn (v - (2:ℝ) • (F *ᵥ v))
    rw [en_sub,en_factor,dotProduct_smul,smul_eq_mul] at hl
    rw [sub_dotProduct]
    unfold en at hl ⊢
    linarith only [hl]
  rw [pull,pull,smul_mulVec,smul_mulVec,en_factor,en_factor,← mulVec_mulVec,
    ← mulVec_mulVec,sub_mulVec,one_mulVec,← mul_add,ha,← mul_assoc,
    sq (R^2),mul_assoc (R^2) (R^2),mul_inv_cancel₀ hx,mul_one]
  exact (mul_le_mul_of_nonneg_left ht (sq_nonneg R)).trans_eq (by ring)

theorem Joint.first (h : Joint U V R F) : Cost (pull U R F) ((R/2)^2) :=
  fun x => (le_add_of_nonneg_right (en_nn _)).trans (h.pair x)

theorem Joint.second (h : Joint U V R F) : Cost (pull V R F) ((R/2)^2) :=
  fun x => (le_add_of_nonneg_left (en_nn _)).trans (h.pair x)

theorem Joint.mass (h : Joint U V R F) :
    Angle.mass F ≤ (R/2)^2 * (Angle.mass U + Angle.mass V) := by
  have hp : Cost (pull (fromCols U V) R F) ((R/2)^2) := by
    intro v
    have he := h.pair v
    simp only [pull,smul_mulVec,en_factor,← mulVec_mulVec,adjoint_sum,mul_add] at he ⊢
    exact he
  have he : F = fromCols U V * pull (fromCols U V) R F := by
    have hx : R^2 ≠ 0 := (inv_pos.mp h.pos).ne'
    apply Matrix.mulVec_injective
    funext x
    rw [pull,← mulVec_mulVec,smul_mulVec,← mulVec_mulVec,sub_mulVec,one_mulVec,
      Matrix.mulVec_smul,h.normal,smul_smul,mul_inv_cancel₀ hx,one_smul]
  exact (congrArg Angle.mass he).trans_le ((hp.right_mul (sq_nonneg _) _).trans_eq
    (by simp [Angle.mass_sum,Fintype.sum_sum_type,Finset.sum_add_distrib]))

end LogRank.Flint
