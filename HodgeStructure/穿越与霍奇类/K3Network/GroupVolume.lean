import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Perm

/-! Integral normalization of the unaveraged alternating tensor.
The common Koszul sign of the cup product is carried by a unit. -/

namespace KSGroups

open Finset Equiv

variable {I : Type*} [Fintype I] [DecidableEq I]

def alternatingSquare (B : Matrix I I ℤ) : ℤ :=
  ∑ τ : Perm I, (Perm.sign τ : ℤ) *
    ∑ σ : Perm I, (Perm.sign σ : ℤ) * ∏ i, B (σ i) (τ i)

theorem signed_row (B : Matrix I I ℤ) (τ : Perm I) :
    (∑ σ : Perm I, (Perm.sign σ : ℤ) * ∏ i, B (σ i) (τ i)) =
      (Perm.sign τ : ℤ) * B.det := by
  simpa [Matrix.det_apply', Matrix.submatrix_apply] using Matrix.det_permute' τ B

theorem volume (B : Matrix I I ℤ) :
    alternatingSquare B = (Nat.factorial (Fintype.card I) : ℤ) * B.det := by
  unfold alternatingSquare
  simp_rw [signed_row, ← mul_assoc, Int.units_coe_mul_self, one_mul]
  simp [Fintype.card_perm]

theorem primitive (B : Matrix I I ℤ) (h : B.det ≠ 0)
    (q : ℤ) (s : ℤˣ)
    (paired : q * alternatingSquare B =
      (s : ℤ) * ((Nat.factorial (Fintype.card I) : ℤ) * B.det)) :
    q = 1 ∨ q = -1 := by
  rw [volume] at paired
  have hfac : (Nat.factorial (Fintype.card I) : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have eq := mul_right_cancel₀ (mul_ne_zero hfac h) paired
  rw [eq]
  rcases Int.units_eq_one_or s with a | a <;> simp [a]

end KSGroups