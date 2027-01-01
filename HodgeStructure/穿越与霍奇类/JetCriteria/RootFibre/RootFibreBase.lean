import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace RootFibre

variable {K : Type*} [Field K]

def q (a b x : K) := x ^ 2 + a * x + b

def On (a b x y : K) : Prop := y ^ 2 = x * q a b x

def dx (r a b x : K) := r ^ 2 * (q a b x / x)

def dy (r b x y : K) := r ^ 3 * (y * (x ^ 2 - b) / x ^ 2)

def da (r a : K) := -2 * r ^ 2 * a

def db (r a b : K) := r ^ 4 * (a ^ 2 - 4 * b)

theorem square (a b x r : K) (hx : x ≠ 0) :
    q (da r a) (db r a b) (dx r a b x) = r ^ 4 * (x ^ 2 - b) ^ 2 / x ^ 2 := by
  unfold dx da db q
  field_simp
  ring

theorem land {a b x y : K} (r : K) (hx : x ≠ 0) (h : On a b x y) :
    On (da r a) (db r a b) (dx r a b x) (dy r b x y) := by
  unfold On at *
  rw [square a b x r hx]
  unfold dx dy
  rw [mul_pow, div_pow, mul_pow, h]
  field_simp

theorem quad_nonzero {a b x y : K} (hy : y ≠ 0)
    (h : On a b x y) : q a b x ≠ 0 := by
  intro he
  exact pow_ne_zero 2 hy (h.trans (by rw [he, mul_zero]))

theorem first_nonzero {a b x y r : K} (hr : r ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : On a b x y) : dx r a b x ≠ 0 := by
  have hc := quad_nonzero hy h
  exact mul_ne_zero (pow_ne_zero _ hr) (div_ne_zero hc hx)

end RootFibre
