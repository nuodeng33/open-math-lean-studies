import MiddleReturnNormal

namespace MiddleReturn

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable {R : Type*} [Ring R] [Algebra K R]

theorem summand {s q r : R} (hs : s * s = s)
    (hq : q * q = q) (hr : r * r = r) (h : r * q = 0)
    (h1 : s * q = q * s) (h2 : s * r = r * s) :
    s * cut q r * (s * cut q r) = s * cut q r := by
  have hp : cut q r * s = s * cut q r := by
    have hl : (1 - q) * s = s * (1 - q) := by rw [sub_mul, mul_sub, one_mul, mul_one,h1]
    have hg : (1 - r) * s = s * (1 - r) := by rw [sub_mul, mul_sub, one_mul, mul_one,h2]
    rw [cut,mul_assoc,hg,← mul_assoc,hl,mul_assoc]
  rw [← mul_assoc, mul_assoc s (cut q r) s,hp,← mul_assoc s s,hs,
    mul_assoc,cut_idem hq hr h]

variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem widen {A : Module.End K V} {P L : Module.End K W} (h : IsUnit A)
    (hl : P * L = L) (d : K) (f : W →ₗ[K] V)
    (hf : ∀ v, P v = v → f v = 0 → v = 0)
    (he : ∀ v, A (f (P v)) = d • f (P v + L v)) : IsUnit (1 + L) := by
  refine unit_on_projector P L hl ?_
  intro v hv hh
  apply hf v hv
  have ha := he v
  rw [hh, map_zero, smul_zero, hv] at ha
  have hr : (↑h.unit⁻¹ : Module.End K V) * A = 1 := h.unit.inv_val
  calc
    f v = (1 : Module.End K V) (f v) := rfl
    _ = 0 := by rw [← hr,mul_apply_eq_comp,ha,map_zero]

theorem vary_target (φ : R →ₐ[K] Module.End K W) {A : Module.End K V}
    {x y e p a b : R} (h : IsUnit A) (hp : p * p = p)
    (he : e * e = e) (hn : cornerNil φ.toRingHom e) (hx : x * e = x)
    (hy : e * y = y) (hm : p * x = x) (hxy : (1 + x * y) * p = b * a)
    (d : K) (f : W →ₗ[K] V)
    (hf : ∀ v, φ p v = v → f v = 0 → v = 0)
    (ht : ∀ v, A (f (φ p v)) = d • f (φ p v + φ (x * y) v)) :
    ∃ u : R, u * (a * p) = p := by
  apply recover φ he hn hx hy _ hp hxy
  rw [map_add,map_one]
  exact widen h (by rw [← map_mul,← mul_assoc,hm]) d f hf ht

end MiddleReturn
