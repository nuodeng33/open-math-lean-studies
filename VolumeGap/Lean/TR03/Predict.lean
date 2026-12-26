module

public import TR03.Extension
import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Least squares as a variational matrix inequality. Every predictor
uses columns from a single prescribed observation set. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {ι κ γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ] {A : Sq ι}

def fit (A : Sq ι) (I : Finset ι) := (principal A I)⁻¹ * ((inc I)ᵀ * A)
def miss (A : Sq ι) (I : Finset ι) : Sq ι := 1 - inc I * fit A I

theorem residual_symm (h : A.PosDef) (I : Finset ι) :
    (residual A I)ᵀ = residual A I := by
  rw [residual_eq]
  simp only [transpose_sub,transpose_mul,transpose_pd h,transpose_pd (pos_principal h I).inv,
    transpose_transpose,Matrix.mul_assoc]

theorem miss_mul (A : Sq ι) (I : Finset ι) : A * miss A I = residual A I := by
  rw [residual_eq,miss,fit,Matrix.mul_sub,Matrix.mul_one]
  simp only [Matrix.mul_assoc]

theorem kills_left (h : A.PosDef) (I : Finset ι) :
    (inc I)ᵀ * residual A I = 0 := by
  have he := congrArg Matrix.transpose (kills h I)
  rwa [transpose_mul,transpose_zero,residual_symm h] at he

theorem residual_loss (h : A.PosDef) (I : Finset ι) :
    (miss A I)ᵀ * A * miss A I = residual A I := by
  rw [Matrix.mul_assoc,miss_mul]
  rw [miss,transpose_sub,transpose_one,transpose_mul,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_assoc,kills_left h,Matrix.mul_zero,sub_zero]

theorem residual_psd (h : A.PosDef) (I : Finset ι) : (residual A I).PosSemidef := by
  have hu := h.posSemidef.conjTranspose_mul_mul_same (miss A I)
  rwa [conjTranspose_eq_transpose_of_trivial,residual_loss h] at hu

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem psd_pull (ha : A.PosSemidef) (B : Matrix ι κ ℝ) : (Bᵀ * A * B).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using ha.conjTranspose_mul_mul_same B

omit [Fintype κ] [DecidableEq κ] in
theorem loss_minimal (h : A.PosDef) (I : Finset ι) (X : Matrix ι κ ℝ) (Y : Matrix I κ ℝ) :
    ((X - inc I * Y)ᵀ * A * (X - inc I * Y) - Xᵀ * residual A I * X).PosSemidef := by
  let U := X - inc I * Y
  let B := miss A I * X
  have hx : A * B = residual A I * X := by
    unfold B
    rw [← Matrix.mul_assoc,miss_mul]
  have hxb : Bᵀ * A = Xᵀ * residual A I := by
    have he := congrArg Matrix.transpose hx
    rwa [transpose_mul,transpose_pd h,transpose_mul (residual A I) X,residual_symm h] at he
  have he : Bᵀ * A * U = Xᵀ * residual A I * X := by
    unfold U
    rw [hxb,Matrix.mul_sub,Matrix.mul_assoc _ (residual A I) (inc I * Y),
      ← Matrix.mul_assoc (residual A I),kills h,Matrix.zero_mul,Matrix.mul_zero,sub_zero]
  have hf : Uᵀ * A * B = Xᵀ * residual A I * X := by
    unfold U
    rw [Matrix.mul_assoc,hx,transpose_sub,transpose_mul,Matrix.sub_mul,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,Matrix.mul_assoc _ (inc I)ᵀ,kills_left h,Matrix.mul_zero,Matrix.zero_mul,sub_zero]
  have hb : Bᵀ * A * B = Xᵀ * residual A I * X := by
    rw [hxb]
    unfold B
    rw [← Matrix.mul_assoc]
    have hk : residual A I * miss A I = residual A I := by
      rw [miss,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,kills h,Matrix.zero_mul,sub_zero]
    rw [Matrix.mul_assoc _ _ (miss A I),hk]
  have ht := psd_pull h.posSemidef (U - B)
  rw [transpose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,he,hf,hb] at ht
  have hv : Uᵀ * A * U - Xᵀ * residual A I * X - (Xᵀ * residual A I * X - Xᵀ * residual A I * X)
      = Uᵀ * A * U - Xᵀ * residual A I * X := by abel
  rwa [hv] at ht

end TR03
