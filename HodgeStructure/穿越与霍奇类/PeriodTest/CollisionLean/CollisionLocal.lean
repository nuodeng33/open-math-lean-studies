import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Ring.Basic

/-! The incidence equation, the chain's exact Jacobian, and the algebra
excluding descent of a cubic term through a quadratic base change. -/

namespace Collision.Local

variable {R : Type*} [CommRing R]

/-- The two complex coordinates are kept independent. In the analytic
application v is the conjugate of w and D is strictly positive. -/
theorem incidence (w v C x y : R)
    (hx : (1+w*v)*x = -C*w) (hy : (1+w*v)*y = -C*v) :
    (1+w*v)*(x+y*w^2+C*w) = 0 := by
  linear_combination hx + w^2 * hy

theorem endpoint (w v C x y : R) [IsDomain R]
    (hd : 1+w*v ≠ 0) (hx : (1+w*v)*x = -C*w) (hy : (1+w*v)*y = -C*v) :
    x+y*w^2+C*w = 0 := by
  exact (mul_eq_zero.mp (incidence w v C x y hx hy)).resolve_left hd

theorem implicit_term (w v C x y A B F : R)
    (hx : (1+w*v)*x = -C*w) (hy : (1+w*v)*y = -C*v)
    (hc : C = F+x*A+y*B) :
    C*(1+w*v+w*A+v*B) = (1+w*v)*F := by
  linear_combination A*hx + B*hy + (1+w*v)*hc

/-- X and Y are derivatives of x and y with respect to v.
The factor 1+w*a cancels the chart denominator of the residue. -/
theorem jacobian (w v C x y a b X Y : R) [IsDomain R]
    (hd : 1+w*v ≠ 0)
    (hx : (1+w*v)*x = -C*w) (hy : (1+w*v)*y = -C*v)
    (dx : (1+w*v)*X+w*x = -w*(a*X+b*Y))
    (dy : (1+w*v)*Y+w*y = -C-v*(a*X+b*Y)) :
    (1+w*v)*(1+w*v+w*a+v*b)*Y = -C*(1+w*a) := by
  apply mul_left_cancel₀ hd
  linear_combination (1+w*v)*(1+w*v+w*a)*dy - (1+w*v)*v*a*dx
    - (1+w*v)*w*hy - w*a*(w*hy-v*hx)

/-- At a collision the leading coefficient is the area density of the sphere,
expressed without using a measure or performing a change of variables. -/
theorem leading (w v C x y X Y : R) [IsDomain R]
    (hd : 1+w*v ≠ 0)
    (hx : (1+w*v)*x = -C*w) (hy : (1+w*v)*y = -C*v)
    (dx : (1+w*v)*X+w*x = 0)
    (dy : (1+w*v)*Y+w*y = -C) :
    (1+w*v)^2*Y = -C := by
  have t := jacobian w v C x y 0 0 X Y hd hx hy (by simpa using dx) (by simpa using dy)
  simpa [pow_two] using t

/-- Scaled primitive at two roots of the translated power. -/
theorem endpoint_difference (r : ℕ) (s z : R) (hz : z^r = 1) :
    ((z*s)^(r+1) - ((r:R)+1)*s^r*(z*s)) -
      (s^(r+1) - ((r:R)+1)*s^r*s) = (r:R)*(1-z)*s^(r+1) := by
  rw [pow_succ, mul_pow, hz, pow_succ]
  ring

theorem cubic_difference (s : R) :
    (s^3 - 3*s^2*s) - ((-s)^3 - 3*s^2*(-s)) = -4*s^3 := by
  ring

/-- Three samples cancel the constant and quadratic Taylor terms. -/
theorem three_samples (a b c s : R) :
    5*(c*s^3-(a+b*s^2)) + 8*(a+b*(2*s)^2-c*(2*s)^3) +
      3*(c*(3*s)^3-(a+b*(3*s)^2)) = 22*c*s^3 := by
  ring

/-- A fourth-order error bound at s, 2s, 3s cannot reconcile a nonzero
cubic coefficient with an even Taylor expansion for small positive s. -/
theorem cubic_obstruction [LinearOrder R] [IsStrictOrderedRing R]
    (a b c K s : R) (hs : 0 < s) (small : 376*K*s < 22*c)
    (h₁ : c*s^3-(a+b*s^2) ≤ K*s^4)
    (h₂ : a+b*(2*s)^2-c*(2*s)^3 ≤ K*(2*s)^4)
    (h₃ : c*(3*s)^3-(a+b*(3*s)^2) ≤ K*(3*s)^4) : False := by
  have h : 22*c*s^3 ≤ 376*K*s^4 := by
    rw [← three_samples a b c s]
    linear_combination 5*h₁ + 8*h₂ + 3*h₃
  have hlt := mul_lt_mul_of_pos_right small (pow_pos hs 3)
  rw [show 376*K*s*s^3 = 376*K*s^4 by ring] at hlt
  exact (not_lt_of_ge h) hlt

end Collision.Local
