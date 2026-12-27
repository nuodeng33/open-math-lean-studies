module

public import TR03.Repeated
public import TR03.Deletion
public import TR03.Budget
public import TR03.Predict
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A regularized inverse and its complementary contraction. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Hard
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {δ : ℝ} (Y : Matrix ι κ ℝ)

def shifted (δ : ℝ) : Sq ι := δ • (1 : Sq ι) + Y * Yᵀ
def ridge (δ : ℝ) : Sq ι := (shifted Y δ)⁻¹
def slack (δ : ℝ) : Sq κ := 1 - Yᵀ * ridge Y δ * Y

omit [Fintype ι] [DecidableEq κ] in
theorem shifted_pos (hδ : 0 < δ) : (shifted Y δ).PosDef := by
  apply (PosDef.one.smul hδ).add_posSemidef
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose Y

omit [DecidableEq κ] in
theorem ridge_pos (hδ : 0 < δ) : (ridge Y δ).PosDef := (shifted_pos Y hδ).inv

omit [DecidableEq κ] in
theorem ridge_product (hδ : 0 < δ) :
    ridge Y δ * (Y * Yᵀ) = 1 - δ • ridge Y δ := by
  have h := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (shifted_pos Y hδ).det_pos.ne')
  change ridge Y δ * (δ • (1 : Sq ι) + Y * Yᵀ) = 1 at h
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one] at h
  exact eq_sub_of_add_eq' h

theorem slack_eq (hδ : 0 < δ) : slack Y δ = δ • ridge Yᵀ δ := by
  have h : slack Y δ * shifted Yᵀ δ = δ • (1 : Sq κ) := by
    rw [slack,shifted,transpose_transpose,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_add,
      Matrix.mul_smul,Matrix.mul_one,Matrix.mul_assoc (Yᵀ * ridge Y δ) Y (Yᵀ * Y),
      ← Matrix.mul_assoc Y,← Matrix.mul_assoc (Yᵀ * ridge Y δ),Matrix.mul_assoc Yᵀ _ (Y * Yᵀ),ridge_product Y hδ,Matrix.mul_sub,
      Matrix.mul_one,Matrix.mul_smul,Matrix.sub_mul,Matrix.smul_mul]
    abel
  have ht := congrArg (· * ridge Yᵀ δ) h
  rwa [Matrix.mul_assoc,show shifted Yᵀ δ * ridge Yᵀ δ = 1 from
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (shifted_pos Yᵀ hδ).det_pos.ne'),
    Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul] at ht

theorem slack_psd (hδ : 0 < δ) : (slack Y δ).PosSemidef := by
  rw [slack_eq Y hδ]
  exact (ridge_pos Yᵀ hδ).posSemidef.smul hδ.le

theorem slack_le (hδ : 0 < δ) : (1 - slack Y δ).PosSemidef := by
  rw [slack,sub_sub_cancel]
  exact psd_pull (ridge_pos Y hδ).posSemidef Y

theorem slack_trace (hδ : 0 < δ) :
    (slack Y δ).trace = (Fintype.card κ : ℝ) - Fintype.card ι + δ * (ridge Y δ).trace := by
  rw [slack,trace_sub,trace_one,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,
    ridge_product Y hδ,trace_sub,trace_one,trace_smul,smul_eq_mul]
  ring

end TR03.Hard
