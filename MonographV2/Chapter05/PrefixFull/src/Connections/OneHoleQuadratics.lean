module

public import Connections.OneHoleSpace

/-! Explicit rows of the square of a quintic. Coefficients are listed
in descending order; the argument to each row is an ordinary power of X. -/

@[expose] public section

namespace MultiplicationBudget.OneHole
open Polynomial
noncomputable section

structure Terms where
  u₅ : ℝ
  u₄ : ℝ
  u₃ : ℝ
  u₂ : ℝ
  u₁ : ℝ
  u₀ : ℝ

namespace Terms

def poly (z : Terms) : ℝ[X] :=
  C z.u₅*X^5 + C z.u₄*X^4 + C z.u₃*X^3 + C z.u₂*X^2 + C z.u₁*X^1 + C z.u₀*X^0

def row (z : Terms) : ℕ → ℝ
  | 3 => 2*z.u₀*z.u₃ + 2*z.u₁*z.u₂
  | 4 => 2*z.u₀*z.u₄ + 2*z.u₁*z.u₃ + z.u₂^2
  | 5 => 2*z.u₀*z.u₅ + 2*z.u₁*z.u₄ + 2*z.u₂*z.u₃
  | 6 => 2*z.u₁*z.u₅ + 2*z.u₂*z.u₄ + z.u₃^2
  | 7 => 2*z.u₂*z.u₅ + 2*z.u₃*z.u₄
  | 8 => 2*z.u₃*z.u₅ + z.u₄^2
  | 9 => 2*z.u₄*z.u₅
  | 10 => z.u₅^2
  | _ => 0

theorem deg (z : Terms) : z.poly.natDegree ≤ 5 := by
  unfold poly
  compute_degree

theorem deg2 (z : Terms) : (z.poly^2).natDegree ≤ 10 :=
  (natDegree_pow_le ..).trans (by have := z.deg; omega)

theorem fit (z : Terms) {a b : ℝ} (h : z.u₃ = a * z.u₄ + b * z.u₅) : Fits a b z.poly := by
  refine ⟨z.deg, ?_⟩
  norm_num [poly, coeff_add, coeff_X, coeff_C_mul_X_pow]
  exact h

set_option maxHeartbeats 1200000 in
theorem square (z : Terms) (k : ℕ) (low : 3 ≤ k) (high : k ≤ 10) :
    (z.poly^2).coeff k = z.row k := by
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  interval_cases k <;>
    norm_num [Finset.sum_range_succ, poly, coeff_add, coeff_X, coeff_C_mul_X_pow, row] <;> ring

end Terms
end
end MultiplicationBudget.OneHole
