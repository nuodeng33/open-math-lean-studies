import SixLiftSetup
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.NormNum

namespace SixLift
open Polynomial

variable {K : Type*} [Field K] [CharZero K]

noncomputable def cubic (a h w : K) : K[X] :=
  6*(1-C h*C w*X)^2 - X*(1+C w^2*X)*C a*(C a-2*C w*(1-C h*C w*X))

theorem cubic_degree {a h w : K} (ha : a ≠ 0) (hh : h ≠ 0) (hw : w ≠ 0) :
    (cubic a h w).natDegree = 3 := by
  have he : cubic a h w =
      C (-2*a*h*w^4)*X^3 + C (6*h^2*w^2-a*(w^2*(a-2*w)+2*h*w^2))*X^2 +
      C (-12*h*w-a*(a-2*w))*X+C 6 := by
    unfold cubic
    simp only [map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat]
    ring
  rw [he]
  exact natDegree_cubic (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) hh)
    (pow_ne_zero 4 hw))

theorem no_square {a h w : K} (ha : a ≠ 0) (hh : h ≠ 0) (hw : w ≠ 0)
    (f g : K[X]) (hf : f ≠ 0) :
    cubic a h w * f^2 ≠ g^2 := by
  have hd := cubic_degree ha hh hw
  have hc : cubic a h w ≠ 0 := by
    intro he
    rw [he,natDegree_zero] at hd
    contradiction
  intro he
  have he' := congrArg natDegree he
  rw [natDegree_mul hc (pow_ne_zero 2 hf),hd,natDegree_pow,natDegree_pow] at he'
  omega

end SixLift
