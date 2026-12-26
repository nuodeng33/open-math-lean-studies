module

public import TensorFrontiers.TR19.Pairing.Bridge

/-! Pair two independent arguments in a common orthogonal multiplication. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TensorFrontiers.TR19

open Pencil Square Hurwitz
open scoped Matrix

variable {a k p q : ℕ}

namespace Pairing

/-- The rows of the first two slots index a product of two basis slices.
The row-vector convention accounts for the transpose on the second factor. -/
def paired (R : Family k q) (i : Fin k) : Family k q :=
  fun j => R i * (R j)ᵀ

theorem blend_paired (R : Family k q) (u v : Fin k → ℝ) :
    combine (blend (paired R) u) v = combine R u * (combine R v)ᵀ := by
  simp only [combine, blend, paired, Matrix.transpose_sum, Matrix.transpose_smul,
    Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum]

variable {R : Family k q}

/-- For every unit first variable the second variable still parametrizes
a norm-preserving multiplication. -/
theorem paired_norm
    (h : ∀ x y, vecSq (y ᵥ* combine R x) = vecSq x * vecSq y)
    (u : Fin k → ℝ) (hu : vecSq u = 1) (v : Fin k → ℝ) (z : Fin q → ℝ) :
    vecSq (z ᵥ* combine (blend (paired R) u) v) = vecSq v * vecSq z := by
  have ht : (combine R v)ᵀ * ((combine R v)ᵀ)ᵀ =
      vecSq v • (1 : Matrix (Fin q) (Fin q) ℝ) := by
    rw [Matrix.transpose_transpose]
    exact gram_flip (gram_of_norm (h v))
  rw [blend_paired, ← Matrix.vecMul_vecMul, norm_of_gram ht, h, hu, one_mul]

theorem paired_basis
    (h : ∀ x y, vecSq (y ᵥ* combine R x) = vecSq x * vecSq y)
    (i j : Fin k) (z : Fin q → ℝ) :
    vecSq (z ᵥ* paired R i j) = 1 * vecSq z := by
  have hu := paired_norm h _ (sq_single i) (Pi.single j 1) z
  have he : blend (paired R) (Pi.single i 1) = paired R i := by
    funext l
    exact combine_basis (fun r => paired R r l) i
  rwa [he, combine_basis, sq_single] at hu

/-- A fixed row of the basis matrices is an orthonormal system.
Consequently every diagonal position records the inner product of the
first two basis inputs. -/
theorem paired_diag
    (h : ∀ x y, vecSq (y ᵥ* combine R x) = vecSq x * vecSq y)
    (i j : Fin k) (s : Fin q) :
    paired R i j s s = if i = j then 1 else 0 := by
  let A : Matrix (Fin k) (Fin q) ℝ := Matrix.of fun r l => R r s l
  have hA (x : Fin k → ℝ) : vecSq (x ᵥ* A) = 1 * vecSq x := by
    have he : x ᵥ* A = combine R x s := by
      ext l
      simp [A, Matrix.vecMul, dotProduct, combine, Matrix.sum_apply]
    have hx := h x (Pi.single s 1)
    rw [Matrix.single_one_vecMul, sq_single, mul_one] at hx
    rw [he, one_mul]
    exact hx
  have he := congrArg (fun M => M i j) (gram_of_norm hA)
  rw [one_smul, Matrix.one_apply] at he
  exact he

end Pairing

end TensorFrontiers.TR19
