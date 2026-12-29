module

public import LogRank.PolarTest
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Nuclear cost under tensor products with a Gram matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotFidelity

open Matrix Angle
open scoped Kronecker
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]

theorem mass_tensor (A : Matrix X Y ℝ) (B : Matrix Z I ℝ) :
    mass (A ⊗ₖ B) = mass A * mass B := by
  have ht : (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := rfl
  rw [mass, ht, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
  rfl

theorem nuclear_tensor_le (A : Matrix X Y ℝ) (B : Matrix Z I ℝ) :
    nuclear (A ⊗ₖ B) ≤ nuclear A * nuclear B := by
  obtain ⟨_, _, L, R, he, hl, hr⟩ := nuclear_factors A
  obtain ⟨_, _, M, N, hf, hm, hn⟩ := nuclear_factors B
  have h := nuclear_charge (L ⊗ₖ M) (R ⊗ₖ N)
  rw [← Matrix.mul_kronecker_mul, ← he, ← hf, mass_tensor, mass_tensor, hl, hm] at h
  apply le_of_sq_le_sq _ (mul_nonneg (nuclear_nn _) (nuclear_nn _))
  rw [sq (nuclear A * nuclear B)]
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul hr hn (mass_nn _) (nuclear_nn _))
    (mul_nonneg (nuclear_nn _) (nuclear_nn _)))

theorem gram_le_mass (W : Matrix Z I ℝ) : nuclear (Wᵀ * W) ≤ mass W := by
  apply le_of_sq_le_sq _ (mass_nn _)
  simpa only [mass_trans, sq] using nuclear_charge Wᵀ W

theorem nuclear_tensor (A : Matrix X Y ℝ) (W : Matrix Z I ℝ) :
    nuclear (A ⊗ₖ (Wᵀ * W)) ≤ nuclear A * mass W :=
  (nuclear_tensor_le _ _).trans (mul_le_mul_of_nonneg_left (gram_le_mass W) (nuclear_nn A))

theorem nuclear_tensor_left (A : Matrix X Y ℝ) (W : Matrix Z I ℝ) :
    nuclear ((Wᵀ * W) ⊗ₖ A) ≤ nuclear A * mass W := by
  rw [mul_comm]
  exact (nuclear_tensor_le _ _).trans
    (mul_le_mul_of_nonneg_right (gram_le_mass W) (nuclear_nn A))

end LogRank.SlotFidelity
