import RootFibreBase

namespace RootFibre

variable {K : Type*} [Field K] [CharZero K]

def slope (a b x y : K) := (3 * x ^ 2 + 2 * a * x + b) / (2 * y)

def tangentX (a b x y : K) := slope a b x y ^ 2 - a - 2 * x

def minusTangentY (a b x y : K) :=
  y + slope a b x y * (tangentX a b x y - x)

theorem tangent_eq {a b x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (h : On a b x y) :
    tangentX a b x y = (x ^ 2 - b) ^ 2 / (4 * x * q a b x) := by
  have hq := quad_nonzero hy h
  unfold tangentX slope
  rw [div_pow, mul_pow, (show y ^ 2 = x * q a b x from h)]
  field_simp
  unfold q
  ring

theorem x_composed {a b x y r s : K} (hr : r ≠ 0) (hrs : r * s = -(1/2 : K))
    (hx : x ≠ 0) (hy : y ≠ 0) (h : On a b x y) :
    dx s (da r a) (db r a b) (dx r a b x) = tangentX a b x y := by
  have hq := quad_nonzero hy h
  rw [tangent_eq hx hy h, dx, square a b x r hx]
  unfold dx
  have hs : s = -(1/2 : K) / r := by rw [eq_div_iff hr, mul_comm, hrs]
  rw [hs]
  field_simp
  ring

end RootFibre
