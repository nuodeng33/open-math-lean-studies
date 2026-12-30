module

public import LogRank.TileHalfBase
public import Mathlib.LinearAlgebra.Matrix.Block

/-! Volumes under real linear combinations and a common scalar. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Matrix Finset
open scoped Classical
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem mass_transform (x : Fin n → E) (A : Matrix (Fin n) (Fin n) ℝ) :
    mass (fun i => ∑ j, A i j • x j) = |A.det| * mass x := by
  have hg : gram ℝ (fun i => ∑ j, A i j • x j) = A * (gram ℝ x * Aᵀ) := by
    ext i k
    rw [gram_apply,sum_inner,Matrix.mul_apply]
    apply sum_congr rfl
    intro j _
    rw [real_inner_smul_left,inner_sum,Matrix.mul_apply]
    apply congrArg (A i j * ·)
    exact sum_congr rfl fun l _ => (real_inner_smul_right _ _ _).trans (mul_comm _ _)
  change Real.sqrt (gram ℝ (fun i => ∑ j, A i j • x j)).det =
    |A.det| * Real.sqrt (gram ℝ x).det
  rw [hg,det_mul,det_mul,det_transpose,mul_comm (gram ℝ x).det,← mul_assoc,← sq,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem mass_scale (x : Fin n → E) (a : ℝ) :
    mass (fun i => a • x i) = |a|^n * mass x := by
  have h := mass_transform x (a • (1 : Matrix (Fin n) (Fin n) ℝ))
  simpa [Matrix.smul_apply,Matrix.one_apply,ite_smul,Matrix.det_smul,abs_pow] using h

end LogRank.Tile
