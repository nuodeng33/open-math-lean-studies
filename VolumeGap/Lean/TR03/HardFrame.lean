module

public import TR03.HardFit
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A contraction on the row space with prescribed trace. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Hard
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {δ : ℝ} {Y : Matrix ι κ ℝ} (h : (Y * Yᵀ).PosDef)
def lift (Y : Matrix ι κ ℝ) := Yᵀ * (Y * Yᵀ)⁻¹
def rowProj (Y : Matrix ι κ ℝ) := lift Y * Y
def test (Y : Matrix ι κ ℝ) (δ : ℝ) := rowProj Y - Yᵀ * ridge Y δ * Y

include h
omit [DecidableEq κ] in
theorem y_lift : Y * lift Y = 1 := by
  rw [lift,← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_pos.ne')

omit [DecidableEq κ] in
theorem lift_y : lift Y * (Y * Yᵀ) = Yᵀ := by
  rw [lift,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_pos.ne'),
    Matrix.mul_one]

omit [DecidableEq κ] in
theorem row_projection : Projection (rowProj Y) := by
  constructor
  · simp only [rowProj,lift,transpose_mul,transpose_transpose,transpose_pd h.inv,
      Matrix.mul_assoc]
  rw [rowProj,Matrix.mul_assoc,← Matrix.mul_assoc Y,y_lift h,Matrix.one_mul]

omit [DecidableEq κ] in
theorem row_trace : (rowProj Y).trace = (Fintype.card ι : ℝ) := by
  rw [rowProj,trace_mul_comm,y_lift h,trace_one]

theorem test_sandwich (δ : ℝ) : rowProj Y * slack Y δ * (rowProj Y)ᵀ = test Y δ := by
  have hp := row_projection h
  have hu : Y * rowProj Y = Y := by rw [rowProj,← Matrix.mul_assoc,y_lift h,Matrix.one_mul]
  have hv : rowProj Y * Yᵀ = Yᵀ := by rw [rowProj,Matrix.mul_assoc,lift_y h]
  rw [hp.symm,slack,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hp.idem,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,hv,Matrix.mul_assoc _ Y,hu,test]

theorem test_psd (hδ : 0 < δ) : (test Y δ).PosSemidef := by
  rw [← test_sandwich h]
  exact compress_psd (slack_psd Y hδ) _

theorem test_le (hδ : 0 < δ) : (1 - test Y δ).PosSemidef := by
  rw [test,sub_sub_eq_add_sub,add_sub_right_comm]
  exact (row_projection h).compl.psd.add (psd_pull (ridge_pos Y hδ).posSemidef _)

omit [DecidableEq κ] in
theorem test_trace (hδ : 0 < δ) : (test Y δ).trace = δ * (ridge Y δ).trace := by
  rw [test,trace_sub,row_trace h,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,
    ridge_product Y hδ,trace_sub,trace_one,trace_smul,smul_eq_mul,sub_sub_cancel]


omit [DecidableEq κ] in
theorem test_eq (hδ : 0 < δ) :
    test Y δ = δ • (lift Y * (1 - δ • ridge Y δ) * (lift Y)ᵀ) := by
  have hz : (Y * Yᵀ) * ridge Y δ = 1 - δ • ridge Y δ := by
    have he := congrArg Matrix.transpose (ridge_product Y hδ)
    rwa [transpose_mul,transpose_pd h,transpose_pd (ridge_pos Y hδ),transpose_sub,
      transpose_one,transpose_smul,transpose_pd (ridge_pos Y hδ)] at he
  have hy : Y * Yᵀ * (lift Y)ᵀ = Y := by
    have he := congrArg Matrix.transpose (lift_y h)
    rwa [transpose_mul,transpose_pd h,transpose_transpose] at he
  have h₁ : Yᵀ * ridge Y δ = lift Y - δ • (lift Y * ridge Y δ) := by
    rw [← lift_y h,Matrix.mul_assoc,hz,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul]
  rw [test,h₁,Matrix.sub_mul,Matrix.smul_mul,rowProj,sub_sub_cancel,
    ← ridge_product Y hδ,Matrix.mul_assoc (lift Y) (ridge Y δ * _),
    Matrix.mul_assoc (ridge Y δ),hy,Matrix.mul_assoc]

omit [DecidableEq κ] in
theorem test_cap (hδ : 0 < δ) :
    (δ • (lift Y * (lift Y)ᵀ) - test Y δ).PosSemidef := by
  rw [test_eq h hδ,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,← smul_sub,sub_sub_cancel]
  exact (compress_psd ((ridge_pos Y hδ).posSemidef.smul hδ.le) _).smul hδ.le

end TR03.Hard
