import ResidueFramePole
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace ResidueFrame

theorem ramified_value {K : Type*} [Field K] [CharZero K] {r u v : K}
    (hr : r≠0) (h : u+v=0) (hs : r^3*(u-v)= -2*r^2) :
    u= -1/r ∧ v=1/r := by
  constructor
  · apply (eq_div_iff hr).mpr
    apply mul_left_cancel₀ (show 2*r^2≠0 by simp [hr])
    linear_combination r^3*h+hs
  · apply (eq_div_iff hr).mpr
    apply mul_left_cancel₀ (show 2*r^2≠0 by simp [hr])
    linear_combination r^3*h-hs

variable {R : Type*} [CommRing R]

def equation (t x y : R) := y^2 - x^3 - t^7*x - t

theorem covariance {z : R} (h : z^19=1) (t x y : R) :
    equation (z^6*t) (z^2*x) (z^3*y) = z^6 * equation t x y := by
  have a : z^44=z^6 := by rw [show 44=19*2+6 by decide,pow_add,pow_mul,h,one_pow,one_mul]
  unfold equation
  linear_combination -t^7*x*a

theorem conormal (s u v : R) :
    s*(2*s^2*v-3*s^3*u) = 2*s^3*v-3*(s^2)^2*u := by ring

theorem signal_power (r : ℕ) (h : 18*r ≤ 22) (hp : 0<r) : r=1 := by omega

theorem characters : (6+2-3 : ℕ)%19=5 ∧ (19-1:ℕ)%19=18 ∧ (7*6+2:ℕ)%19=6 := by
  decide

end ResidueFrame
