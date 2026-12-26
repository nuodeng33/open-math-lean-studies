module

public import TR03.Sequential
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebraic comparison of the prediction losses before and after
grouping. The arguments use real matrices and finite sums throughout. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {ι κ γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ]
    {K C : Sq ι} {G H : Sq κ} {U : Matrix ι κ ℝ} {a : ℝ}

omit [Fintype κ] [DecidableEq κ] [Fintype γ] [DecidableEq γ] in
theorem exact_loss (hK : K.PosDef) (I : Finset ι) (T : Matrix ι κ ℝ) :
    Tᵀ * residual K I * T =
      (T - inc I * (fit K I * T))ᵀ * K * (T - inc I * (fit K I * T)) := by
  have he : T - inc I * (fit K I * T) = miss K I * T := by
    rw [miss,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc]
  rw [he,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ _ K,
    Matrix.mul_assoc _ _ (miss K I),residual_loss hK]

omit [Fintype γ] [DecidableEq γ] in
theorem compressed_loss (hu : Uᵀ * U = 1) (hC : Cᵀ = C) (hc : C * U = 0)
    (hk : K = U * H * Uᵀ + C) (I : Finset ι) (X : Matrix κ γ ℝ) (Y : Matrix I γ ℝ) :
    (U * X - inc I * Y)ᵀ * K * (U * X - inc I * Y) =
      (X - Uᵀ * inc I * Y)ᵀ * H * (X - Uᵀ * inc I * Y) +
      Yᵀ * principal C I * Y := by
  let R := U * X - inc I * Y
  have hr : Uᵀ * R = X - Uᵀ * inc I * Y := by
    unfold R
    rw [Matrix.mul_sub,← Matrix.mul_assoc,hu,Matrix.one_mul,← Matrix.mul_assoc]
  have ht : Uᵀ * C = 0 := by
    simpa only [transpose_mul,transpose_zero,hC] using congrArg Matrix.transpose hc
  have he : Rᵀ * C * R = Yᵀ * principal C I * Y := by
    unfold R
    rw [Matrix.mul_sub,Matrix.mul_assoc _ C (U * X),← Matrix.mul_assoc C U,hc,
      Matrix.zero_mul,Matrix.mul_zero,transpose_sub,transpose_mul,transpose_mul,
      Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_assoc _ Uᵀ C,ht,
      Matrix.mul_zero,Matrix.zero_mul,zero_sub,zero_sub,neg_neg,← sandwich]
    simp only [Matrix.mul_assoc]
  change Rᵀ * K * R = _
  rw [hk,Matrix.mul_add,Matrix.add_mul,he,← hr,transpose_mul,transpose_transpose]
  simp only [Matrix.mul_assoc]

omit [Fintype γ] [DecidableEq γ] in
theorem core_loss (hg : G = H + a • (1 : Sq κ)) (X : Matrix κ γ ℝ)
    {I : Type*} [Fintype I] (D : Matrix κ I ℝ) (Y : Matrix I γ ℝ)
    (ho : Xᵀ * D = 0) :
    (X-D*Y)ᵀ * G * (X-D*Y) =
      (X-D*Y)ᵀ * H * (X-D*Y) + a • (Xᵀ*X) + Yᵀ * (a • (Dᵀ * D)) * Y := by
  have ht : Dᵀ * X = 0 := by
    simpa only [transpose_mul,transpose_transpose,transpose_zero] using congrArg Matrix.transpose ho
  have he : (X-D*Y)ᵀ * (X-D*Y) = Xᵀ*X + Yᵀ * (Dᵀ*D) * Y := by
    rw [transpose_sub,transpose_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,
      Matrix.mul_assoc _ Dᵀ X,ht,Matrix.mul_zero,sub_zero,← Matrix.mul_assoc Xᵀ D,ho,
      Matrix.zero_mul,zero_sub,sub_neg_eq_add]
    simp only [Matrix.mul_assoc]
  rw [hg,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,he,smul_add,Matrix.mul_smul,Matrix.smul_mul,add_assoc]

end TR03
