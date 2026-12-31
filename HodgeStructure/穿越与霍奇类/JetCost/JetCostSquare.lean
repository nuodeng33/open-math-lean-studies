import Mathlib.NumberTheory.SumFourSquares
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

namespace JetCost

open Matrix

def four (a b c d : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a]

theorem gram (a b c d : ℤ) :
    (four a b c d)ᵀ * four a b c d =
      (a^2 + b^2 + c^2 + d^2) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [four,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

theorem four_degree (A : Matrix (Fin 4) (Fin 4) ℤ) (t : ℤ)
    (hh : Aᵀ * A = t • (1 : Matrix (Fin 4) (Fin 4) ℤ)) :
    A.det^2 = t^4 := by
  have h := congrArg Matrix.det hh
  simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul,
    Fintype.card_fin, Matrix.det_one, mul_one, sq] using h

theorem every_degree (k : ℕ) :
    ∃ A : Matrix (Fin 4) (Fin 4) ℤ, Aᵀ * A = (k : ℤ) • 1 ∧
      A.det^2 = (k : ℤ)^4 := by
  obtain ⟨a,b,c,d,rfl⟩ := Nat.sum_four_squares k
  refine ⟨four a b c d, ?_, ?_⟩
  · push_cast
    exact gram _ _ _ _
  · push_cast
    exact four_degree _ _ (gram _ _ _ _)

end JetCost
