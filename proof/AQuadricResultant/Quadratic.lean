module

public import AQuadricResultant.ChartEval

/-! A nonvanishing quadratic discriminant gives an explicit Bézout identity with the derivative. -/
@[expose] public section
namespace MultiplicationBudget.AQuadricResultant
open Polynomial
open scoped Classical
noncomputable section

variable {K : Type*} [Field K]

def quad (a b c : K) : K[X] := ofFn 3 ![c,b,a]

theorem quad_eq (a b c : K) :
    quad a b c = C a * X^2 + C b * X + C c := by
  rw [quad, ofFn_eq_sum_monomial]
  simp [Fin.sum_univ_succ, ← C_mul_X_pow_eq_monomial]
  ring

theorem quad_derivative (a b c : K) :
    (quad a b c).derivative = C (2*a) * X + C b := by
  rw [quad_eq]
  simp [derivative_add, derivative_mul, derivative_pow, map_mul]
  ring

theorem quad_disc_identity (a b c : K) :
    C (4*a) * quad a b c - (quad a b c).derivative^2 =
      C (4*a*c-b^2) := by
  rw [quad_derivative, quad_eq]
  simp only [map_sub, map_mul, map_pow, map_ofNat]
  ring

theorem quad_coprime (a b c : K) (h : 4*a*c-b^2 ≠ 0) :
    IsCoprime (quad a b c) (quad a b c).derivative := by
  let z : K[X] := C ((4*a*c-b^2)⁻¹)
  refine ⟨z * C (4*a), -z * (quad a b c).derivative, ?_⟩
  calc
    _ = z * (C (4*a) * quad a b c - (quad a b c).derivative^2) := by ring
    _ = z * C (4*a*c-b^2) := by rw [quad_disc_identity]
    _ = 1 := by dsimp [z]; rw [← C_mul, inv_mul_cancel₀ h, C_1]

end
end MultiplicationBudget.AQuadricResultant
