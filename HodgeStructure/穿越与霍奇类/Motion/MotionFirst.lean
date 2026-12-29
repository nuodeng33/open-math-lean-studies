import MotionBlock
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

noncomputable section
namespace PeriodMotion
open Matrix
variable {ι κ U F : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable [Field F] [NeZero (2:F)] [AddCommGroup U] [Module F U]
variable {J : Matrix ι ι F} {K : Matrix κ κ F} {T : Matrix κ ι F}
variable {B : U →ₗ[F] Matrix ι κ F} {g : U →ₗ[F] U →ₗ[F] F} {u : U}

def first (J : Matrix ι ι F) (K : Matrix κ κ F)
    (B : U →ₗ[F] Matrix ι κ F) (g : U →ₗ[F] U →ₗ[F] F) (u : U)
    (T : Matrix κ ι F) : Prop :=
  J*Tᵀ=B u ∧ ∀ v : U, cross T (B v) = g u v • K

def full (J : Matrix ι ι F) (K : Matrix κ κ F)
    (B : U →ₗ[F] Matrix ι κ F) (g : U →ₗ[F] U →ₗ[F] F) (u : U)
    (T : Matrix κ ι F) : Prop :=
  block J (B u) ((-(g u u / 2)) • K) = inclusion T * J * (inclusion T)ᵀ ∧
   ∀ v, quotient T * block (0 : Matrix ι ι F) (B v) ((-g u v) • K) * (quotient T)ᵀ = 0

theorem exact_iff (hJ : Jᵀ = -J) :
    full J K B g u T ↔ first J K B g u T := by
  constructor
  · rintro ⟨he,hf⟩
    have ht : (inclusion T)ᵀ = fromCols (1 : Matrix ι ι F) Tᵀ := by
      rw [inclusion, Matrix.transpose_fromRows,transpose_one]
    rw [ht,inclusion,fromRows_mul,fromRows_mul_fromCols,Matrix.one_mul,
      block,fromBlocks_inj] at he
    refine ⟨he.2.1.symm, fun v => ?_⟩
    have hz := hf v
    rwa [quotientBlock,sub_eq_zero] at hz
  · rintro ⟨he,hf⟩
    refine ⟨period hJ he ?_,fun v => ?_⟩
    · rw [mul_comm (2:F),div_mul_cancel₀ _ (two_ne_zero (α:=F))]
      exact hf u
    · rw [quotientBlock,hf v,sub_self]

end PeriodMotion
