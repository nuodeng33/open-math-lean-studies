module

public import TR03.HardRidge
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Deleting rows before measuring an inverse trace. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Hard
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {δ : ℝ} (Y : Matrix ι κ ℝ) (I : Finset ι)

def rows := (inc I)ᵀ * Y

omit [Fintype κ] [DecidableEq κ] in
theorem rows_eq : rows Y I = Y.submatrix Subtype.val id := by
  ext i j
  simp [rows,Matrix.mul_apply,inc,Function.swap,ite_mul]

omit [DecidableEq κ] in
theorem shifted_block (δ : ℝ) :
    principal (shifted Y δ) I = shifted (rows Y I) δ := by
  rw [← sandwich,shifted,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul,
    Matrix.smul_mul,inc_isometry,shifted,rows,transpose_mul,transpose_transpose]
  simp only [Matrix.mul_assoc]

omit [DecidableEq κ] in
theorem ridge_sub (hδ : 0 < δ) :
    (ridge (rows Y I) δ).trace ≤ (ridge Y δ).trace := by
  have h := invTrace_le (shifted_pos Y hδ) I
  rwa [invTrace,shifted_block] at h

omit [DecidableEq κ] in
theorem shifted_cross (δ : ℝ) :
    (inc I)ᵀ * shifted Y δ * inc Iᶜ = rows Y I * (rows Y Iᶜ)ᵀ := by
  rw [shifted,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul,Matrix.smul_mul,
    inc_orth,smul_zero,zero_add,rows,rows,transpose_mul,transpose_transpose]
  simp only [Matrix.mul_assoc]

theorem inverse_block (hδ : 0 < δ) :
    (principal (ridge Y δ) Iᶜ)⁻¹ =
      δ • 1 + rows Y Iᶜ * slack (rows Y I) δ * (rows Y Iᶜ)ᵀ := by
  have h := congrArg Matrix.transpose (shifted_cross Y I δ)
  rw [transpose_mul,transpose_mul,transpose_pd (shifted_pos Y hδ),transpose_transpose,
    ← Matrix.mul_assoc,transpose_mul,transpose_transpose] at h
  rw [ridge,precision_block (shifted_pos Y hδ),residual_eq,Matrix.mul_sub,Matrix.sub_mul,
    sandwich,shifted_block,← Matrix.mul_assoc (inc Iᶜ)ᵀ,← Matrix.mul_assoc (inc Iᶜ)ᵀ,
    ← Matrix.mul_assoc (inc Iᶜ)ᵀ,h,
    Matrix.mul_assoc _ ((inc I)ᵀ * shifted Y δ),shifted_cross,shifted_block,shifted,
    slack,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,ridge,← add_sub_assoc]
  simp only [Matrix.mul_assoc]

theorem reciprocal_diag {H : Sq ι} (hH : H.PosDef) {a : ℝ} (ha : 0 < a)
    (i : ι) (hi : H i i ≤ a) : 1/a ≤ H⁻¹ i i := by
  have h := small_energy hH (div_pos ha (show (0:ℝ) < 4 by norm_num)) (i := i)
    (x := Pi.single i 1) (Pi.single_eq_same ..)
  rw [mulVec_single_one,single_dotProduct,Matrix.col_apply,one_mul,show 4 * (a / 4) = a by ring] at h
  exact h hi

end TR03.Hard
