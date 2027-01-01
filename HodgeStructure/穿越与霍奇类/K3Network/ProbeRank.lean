import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel

/-! Over an arbitrary field, a rank-s change of the entire matrix of covectors
can hide at most 2(s+b) differing coefficients, with rank deficit b.
The bound uses the full bilinear identity. -/
namespace KSProbe
open Matrix
open scoped Classical
variable {K I T : Type} [Field K] [Fintype I] [Fintype T] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem rankSum (A B : Matrix I T K) : (A + B).rank ≤ A.rank + B.rank := by
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin,
    ← finrank_range_mulVecLin, mulVecLin_add]
  refine (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans ?_
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    A.mulVecLin.range B.mulVecLin.range
  omega

theorem rankShift (A R : Matrix I T K) (u v : I → K)
    (h : Aᵀ * diagonal u * A = (A + R)ᵀ * diagonal v * (A + R)) :
    (Aᵀ * diagonal (u - v) * A).rank ≤ 2 * R.rank := by
  have he :
      Aᵀ * diagonal (u - v) * A =
      Rᵀ * diagonal v * (A + R) + Aᵀ * diagonal v * R := by
    have hd : diagonal (u - v) = diagonal u - diagonal v := (diagonal_sub u v).symm
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, h, transpose_add,
      Matrix.add_mul, Matrix.add_mul, Matrix.mul_add (Aᵀ * diagonal v)]
    abel
  rw [he, two_mul]
  refine (rankSum _ _).trans (Nat.add_le_add ?_ (rank_mul_le_right _ _))
  exact ((rank_mul_le_left _ _).trans (rank_mul_le_left _ _)).trans_eq
    (rank_transpose _)

theorem rankMissing (A R : Matrix I T K) (u v : I → K) (b : ℕ)
    (hr : Fintype.card I ≤ A.rank + b)
    (h : Aᵀ * diagonal u * A = (A + R)ᵀ * diagonal v * (A + R)) :
    Fintype.card {i : I // u i ≠ v i} ≤ 2 * (R.rank + b) := by
  classical
  have h₁ := rank_mul_ge Aᵀ (diagonal (u - v))
  have h₂ := rank_mul_ge (Aᵀ * diagonal (u - v)) A
  have h₃ := rankShift A R u v h
  rw [rank_transpose, rank_diagonal] at h₁
  simp only [Pi.sub_apply, ne_eq, sub_eq_zero] at h₁ ⊢
  omega

end KSProbe
