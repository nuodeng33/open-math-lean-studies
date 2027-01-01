import Mathlib.Algebra.CharZero.Infinite
import TwoTermsInverse

namespace TwoTerms

open Polynomial

variable {A : Type*} [Ring A] [Algebra ℚ A]

theorem dual_rule {a : A} {r : ℚ → A} (h : ∀ t : ℚ, (1-t • a)*r t = 1)
    (l : A →ₗ[ℚ] ℚ) {p q : ℚ[X]}
    (hp : ∀ t, p.eval t = l (r t)) (hq : ∀ t, q.eval t = pre a l (r t)) :
    p = C (l 1)+q*X := by
  apply Polynomial.funext
  intro t
  rw [hp,eval_add,eval_C,eval_mul,eval_X,hq]
  change l (r t) = l 1 + l (a*r t)*t
  have he := congrArg l (inverse_step h t)
  rw [map_add,map_smul,smul_eq_mul,mul_comm t] at he
  exact he

end TwoTerms
