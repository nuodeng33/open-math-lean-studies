import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

noncomputable section
namespace PeriodMotion
open Matrix
variable {ι κ U F : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable [Field F] [NeZero (2:F)]

def inclusion (T : Matrix κ ι F) := fromRows (1 : Matrix ι ι F) T
def quotient (T : Matrix κ ι F) := fromCols (-T) (1 : Matrix κ κ F)
def block (J : Matrix ι ι F) (B : Matrix ι κ F) (D : Matrix κ κ F) :=
  fromBlocks J B (-Bᵀ) D

def cross (T : Matrix κ ι F) (B : Matrix ι κ F) := Bᵀ*Tᵀ-T*B

variable {J : Matrix ι ι F} {K : Matrix κ κ F} {B : Matrix ι κ F}
variable {T : Matrix κ ι F} {c d : F}

omit [Fintype κ] [DecidableEq κ] [DecidableEq ι] [NeZero (2:F)] in
theorem skewSwitch (hJ : Jᵀ = -J) (h : J*Tᵀ=B) : T*J = -Bᵀ := by
  rw [←h,transpose_mul,hJ,transpose_transpose,Matrix.mul_neg,neg_neg]

omit [Fintype κ] [DecidableEq κ] [DecidableEq ι] in
theorem closeSquare (hJ : Jᵀ = -J) (h : J*Tᵀ=B)
    (h₂ : cross T B = (2*d) • K) : (T*J)*Tᵀ = (-d) • K := by
  have hx : cross T B = (2:F) • (-(T*J*Tᵀ)) := by
    rw [cross,←h,transpose_mul,hJ,transpose_transpose,Matrix.mul_neg,
      Matrix.neg_mul,←Matrix.mul_assoc,sub_eq_add_neg,two_smul]
  rw [hx,SemigroupAction.mul_smul] at h₂
  have hh := smul_right_injective (Matrix κ κ F) (two_ne_zero (α:=F)) h₂
  rw [neg_smul,←hh,neg_neg]

omit [Fintype κ] [DecidableEq κ] in
theorem period (hJ : Jᵀ = -J) (h : J*Tᵀ=B)
    (h₂ : cross T B = (2*d) • K) :
    block J B ((-d) • K) = inclusion T * J * (inclusion T)ᵀ := by
  have ht : (inclusion T)ᵀ = fromCols (1 : Matrix ι ι F) Tᵀ := by
    rw [inclusion, Matrix.transpose_fromRows,transpose_one]
  rw [ht,inclusion,fromRows_mul,fromRows_mul_fromCols,Matrix.one_mul,Matrix.mul_one,Matrix.mul_one,h,
    closeSquare hJ h h₂,skewSwitch hJ h,block]

omit [DecidableEq ι] [NeZero (2:F)] in
theorem quotientBlock :
    quotient T * block (0 : Matrix ι ι F) B ((-c) • K) * (quotient T)ᵀ =
    cross T B - c • K := by
  have ht : (quotient T)ᵀ = fromRows (-Tᵀ) (1 : Matrix κ κ F) := by
    rw [quotient, Matrix.transpose_fromCols,transpose_one,transpose_neg]
  rw [ht,quotient,block,fromCols_mul_fromBlocks,fromCols_mul_fromRows,Matrix.mul_zero,
    Matrix.one_mul,Matrix.one_mul,Matrix.mul_one,zero_add,Matrix.neg_mul,Matrix.mul_neg,neg_neg,Matrix.neg_mul,
    neg_smul,cross]
  abel

end PeriodMotion
