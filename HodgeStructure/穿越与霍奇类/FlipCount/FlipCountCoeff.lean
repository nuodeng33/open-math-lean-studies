import FlipCountOde

namespace FlipCount

open Polynomial

theorem one : P.coeff 1 = -103 := by
  have he := congrArg (fun p : ℤ[X] => p.coeff 0) identity
  simp only [coeff_sub, coeff_mul_X_pow', coeff_C_mul, coeff_derivative, zero] at he
  norm_num at he
  exact he

theorem next_coeff (j : ℕ) :
    P.coeff (j+2)*((j:ℤ)+2) =
      (-103)*P.coeff (j+1) - (145-j:ℤ)*P.coeff j := by
  have he := congrArg (fun p : ℤ[X] => p.coeff (j+1)) identity
  change (derivative P - derivative P * X^2).coeff (j+1) = _ at he
  rw [coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_mul_X, coeff_mul_X_pow',
    coeff_derivative] at he
  cases j with
  | zero =>
    norm_num at he ⊢
    linarith
  | succ k =>
    rw [ite_eq_left (by omega), show k.succ + 1 - 2 = k by omega, coeff_derivative] at he
    simp only [Nat.cast_add, Nat.cast_one] at he ⊢
    linarith

end FlipCount
