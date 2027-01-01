import TwinCurveSign

namespace TwinCurve

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem opposite_witness {A : Module.End K V} {t y : K} (hc : y^2 = t^3+t)
    {v : V} (hv : v ≠ 0) (he : A v = t • v) :
    ∃ p : V × V, p ≠ 0 ∧ doubleMap A p = t • p ∧ lift A p = (-y) • p := by
  have h := (joint_first (A := A) (show (-y)^2 = t^3+t by rw [neg_sq,hc])
    ((-y) • v,v)).mpr ⟨he,rfl⟩
  rw [joint_iff,pow_one,pow_one,ker_iff,ker_iff] at h
  exact ⟨_,fun e => hv (congrArg Prod.snd e),h⟩

theorem not_positive [LinearOrder K] [IsStrictOrderedRing K]
    {A : Module.End K V} {t y : K} (ht : 0 < t) (hc : y^2 = t^3+t) (hy : 0 < y)
    {v : V} (hv : v ≠ 0) (he : A v = t • v) :
    ¬ ∀ (x z : K) (p : V × V), 0 < x → p ≠ 0 →
      doubleMap A p = x • p → lift A p = z • p → 0 < z := by
  intro allpos
  obtain ⟨p,hp,hx,hz⟩ := opposite_witness hc hv he
  exact (not_lt.mpr (neg_nonpos.mpr hy.le)) (allpos t (-y) p ht hp hx hz)

end TwinCurve
