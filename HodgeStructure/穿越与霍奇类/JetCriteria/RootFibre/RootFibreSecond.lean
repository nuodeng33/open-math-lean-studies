import RootFibreTangent

namespace RootFibre

variable {K : Type*} [Field K] [CharZero K]

theorem y_composed {a b x y r s : K} (hr : r ≠ 0) (hrs : r * s = -(1/2 : K))
    (hx : x ≠ 0) (hy : y ≠ 0) (h : On a b x y) :
    dy s (db r a b) (dx r a b x) (dy r b x y) = minusTangentY a b x y := by
  have hq := quad_nonzero hy h
  have hs : s = -(1/2 : K) / r := by rw [eq_div_iff hr, mul_comm, hrs]
  unfold minusTangentY
  rw [tangent_eq hx hy h,hs]
  unfold dx dy db slope
  field_simp
  ring_nf
  rw [show y ^ 2 = x * q a b x from h]
  unfold q
  ring

end RootFibre
