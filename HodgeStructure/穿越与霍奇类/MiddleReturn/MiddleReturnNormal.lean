import MiddleReturnTogether

namespace MiddleReturn

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem normalize [FiniteDimensional K V] {A P L : Module.End K V}
    (h : IsUnit A) (hl : P * L = L) (d : K)
    (he : A * P = d • (P + L)) : IsUnit (1 + L) := by
  refine unit_on_projector P L hl ?_
  intro v hv hh
  have ha : A v = 0 := by
    calc
      A v = A (P v) := congrArg A hv.symm
      _ = (A * P) v := rfl
      _ = 0 := by rw [he, LinearMap.smul_apply, LinearMap.add_apply, hh, smul_zero]
  have hr : (↑h.unit⁻¹ : Module.End K V) * A = 1 := h.unit.inv_val
  calc
    v = ((1 : Module.End K V) v) := rfl
    _ = 0 := by rw [← hr,mul_apply_eq_comp,ha,map_zero]

variable {R : Type*} [Ring R] [Algebra K R] [FiniteDimensional K V]

theorem normalize_image (φ : R →ₐ[K] Module.End K V) {A : Module.End K V} {p x y : R}
    (h : IsUnit A) (hx : p * x = x) (d : K)
    (he : A * φ p = d • (φ p + φ (x * y))) : IsUnit (φ (1 + x * y)) := by
  rw [map_add,map_one]
  exact normalize h (by rw [← map_mul,← mul_assoc,hx]) d he

end MiddleReturn
