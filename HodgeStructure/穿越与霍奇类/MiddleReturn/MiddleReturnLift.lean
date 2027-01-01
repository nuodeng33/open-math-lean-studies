import MiddleReturnReflect

namespace MiddleReturn

variable {R T K : Type*} [Field K] [Ring R] [Ring T] [Algebra K R] [Algebra K T]
    [FiniteDimensional K T] (φ : R →ₐ[K] T)

theorem lift_product {x y e : R} (he : e * e = e) (hn : cornerNil φ.toRingHom e)
    (hx : x * e = x) (hy : e * y = y) (h : IsUnit (φ (1 + x * y))) :
    IsUnit (1 + x * y) := by
  have hs : IsUnit (φ (1 + y * x)) := by
    rw [map_add,map_one,map_mul] at h ⊢
    exact exchange h
  obtain ⟨b,hl,hr⟩ := in_range φ hs
  have hu : IsUnit (1 + y * x) :=
    reflect_corner he hn (by rw [← mul_assoc,hy]) (by rw [mul_assoc,hx]) hl hr
  exact exchange hu

theorem recover {x y e p a b : R} (he : e * e = e) (hn : cornerNil φ.toRingHom e)
    (hx : x * e = x) (hy : e * y = y) (h : IsUnit (φ (1 + x * y)))
    (hp : p * p = p) (hxy : (1 + x * y) * p = b * a) :
    ∃ d : R, d * (a * p) = p := by
  have hu := lift_product φ he hn hx hy h
  refine ⟨↑hu.unit⁻¹ * b, ?_⟩
  rw [mul_assoc, ← mul_assoc b, ← hxy, mul_assoc (1 + x * y), hp, ← mul_assoc]
  exact (congrArg (· * p) hu.unit.inv_val).trans (one_mul p)

end MiddleReturn
