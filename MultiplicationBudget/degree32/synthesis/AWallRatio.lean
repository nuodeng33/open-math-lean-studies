import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace MF25.AWallRatio

def a (s : ℝ) := s*(2-s)*(s+1)
def b (s : ℝ) := (1-3*s)*(s+2)
noncomputable def L (s : ℝ) := b s / a s

theorem denominator {s : ℝ} (hs : 2*s^2 = 3) : a s ≠ 0 := by
  have he : a s = (s+3)/2 := by
    unfold a
    linear_combination (1-s)*hs/2
  have hl : -3 < s := by linarith [sq_nonneg (s+2)]
  linarith

theorem wall_ratio {s : ℝ} (hs : 2*s^2 = 3) : L s = -10*s/3 := by
  apply (div_eq_iff (denominator hs)).mpr
  unfold a b
  linear_combination (-5*s^2 + 5*s - 2)*hs/3

theorem derivative_pivot {s : ℝ} (hs : 2*s^2 = 3) : (43-10*s)/12 ≠ 0 := by
  linarith [sq_nonneg (s-2)]

theorem second_coefficient {R : Type*} [CommRing R] {l1 C v l u : R}
    (l2 v1 u1 : R) (he : l1*C - v + l*u = 0) :
    l2*C^2 - C*v1 + u*(l1*C-v) + l*(u^2+C*u1) = l2*C^2 + C*(l*u1-v1) := by
  linear_combination u*he

end MF25.AWallRatio
