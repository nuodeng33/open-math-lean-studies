import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Sum

namespace KSAxes
open Matrix
variable {K I : Type} [Field K] [CharZero K]

theorem diagZero (A : Matrix I I K) (ha : Aᵀ = -A) (i : I) : A i i = 0 := by
  have h : A i i = -A i i := congrArg (fun M => M i i) ha
  apply (mul_eq_zero.mp (show 2 * (A i i) = 0 by rw [two_mul, ← sub_neg_eq_add, ← h, sub_self])).resolve_left
  exact two_ne_zero

omit [CharZero K] in
theorem invSkew [Fintype I] [DecidableEq I] (A : Matrix I I K) [Invertible A]
    (ha : Aᵀ = -A) : (⅟ A)ᵀ = -(⅟ A) := by
  have h := congrArg Matrix.transpose (mul_invOf_self A)
  rw [transpose_mul, ha, Matrix.mul_neg, transpose_one] at h
  have g := congrArg (fun M => M * ⅟ A) h
  simp only [Matrix.neg_mul, Matrix.mul_assoc, mul_invOf_self, Matrix.mul_one, Matrix.one_mul] at g
  exact neg_eq_iff_eq_neg.mp g

omit [CharZero K] in
theorem pivot [Fintype I] [DecidableEq I] (A : Matrix (Fin 2) (Fin 2) K) [Invertible A]
    (B : Matrix (Fin 2) I K) (D : Matrix I I K) (ha : Aᵀ = -A) (hd : Dᵀ = -D) :
    (D - (-Bᵀ) * ⅟ A * B)ᵀ = -(D - (-Bᵀ) * ⅟ A * B) := by
  simp only [transpose_sub, transpose_mul, transpose_neg, transpose_transpose, hd, invSkew A ha,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  abel

theorem firstSquare (A : Matrix (Fin 2) (Fin 2) K) (ha : Aᵀ = -A) : A.det = A 0 1 ^ 2 := by
  have b : A 1 0 = - A 0 1 := congrArg (fun M => M 0 1) ha
  rw [Matrix.det_fin_two, diagZero A ha 0, b]
  ring

end KSAxes
