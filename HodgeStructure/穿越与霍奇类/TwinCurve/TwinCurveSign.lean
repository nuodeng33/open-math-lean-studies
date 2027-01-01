import TwinCurveFinite

namespace TwinCurve

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [CharZero K]

theorem negative_size {A : Module.End K V} {t y : K} (ha : ReducedAt A t)
    (hc : y^2 = t^3+t) (hy : y ≠ 0) (n : ℕ) :
    Module.finrank K (joint (doubleMap A) (lift A) t (-y) (n+1)) =
    Module.finrank K (joint (doubleMap A) (lift A) t y (n+1)) := by
  rw [same_dimension ha hc hy,
    same_dimension ha (show (-y)^2 = t^3+t by rw [neg_sq,hc]) (neg_ne_zero.mpr hy)]

theorem apart {A : Module.End K V} {t y : K} (ha : ReducedAt A t)
    (hc : y^2 = t^3+t) (hy : y ≠ 0) (n : ℕ) :
    Disjoint (joint (doubleMap A) (lift A) t (-y) (n+1))
      (joint (doubleMap A) (lift A) t y (n+1)) := by
  rw [Submodule.disjoint_def]
  intro p hm hp
  have em := ((joint_formula ha (show (-y)^2 = t^3+t by rw [neg_sq,hc])
    (neg_ne_zero.mpr hy) n p).mp hm).2
  have ep := ((joint_formula ha hc hy n p).mp hp).2
  have hz : (2*y) • p.2 = 0 := by
    rw [two_mul, add_smul, ← ep]
    nth_rw 1 [em]
    rw [neg_smul,← ep,neg_add_cancel]
  have h2 := (smul_eq_zero.mp hz).resolve_left (mul_ne_zero two_ne_zero hy)
  exact Prod.ext (ep.trans (by rw [h2,smul_zero];rfl)) h2

end TwinCurve
