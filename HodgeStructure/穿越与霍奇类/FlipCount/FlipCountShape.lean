import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace FlipCount
open Polynomial

noncomputable def P : ℤ[X] := (1+X)^21 * (1-X)^124

theorem factored (x u v : ℤ[X]) :
    (21*u*v*(1-x)-124*u*v*(1+x)) =
      C (-103:ℤ)*(u*v) - C (145:ℤ)*(u*v*x) := by
  norm_num
  ring

theorem zero : P.coeff 0 = 1 := by
  unfold P
  rw [← constantCoeff_apply, map_mul, map_pow, map_pow, map_add, map_sub, map_one]
  simp

end FlipCount
