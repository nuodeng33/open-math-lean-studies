import TwinCurveIterate

namespace TwinCurve

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [CharZero K]

theorem generalized {X H : Module.End K V} {t y : K} (hg : Good X H)
    (ha : ReducedAt X t) (hc : y^2 = t^3+t) (hy : y ≠ 0) (n : ℕ) :
    joint X H t y (n+1) = joint X H t y 1 := by
  ext p
  rw [joint_iff,joint_iff,pow_one,pow_one]
  constructor
  · rintro ⟨hx,hh⟩
    have he := ha _ _ hx
    have hh2 : (H^2) p = (y^2) • p := by
      rw [hg.sq]
      exact eigen_cubic he hc
    exact ⟨(ker_iff ..).mpr he,single_minus hh2 hy hh⟩
  rintro ⟨he,hh⟩
  exact ⟨annihilates ((ker_iff ..).mp he) n,annihilates ((ker_iff ..).mp hh) n⟩

theorem joint_formula {A : Module.End K V} {t y : K} (ha : ReducedAt A t)
    (hc : y^2 = t^3+t) (hy : y ≠ 0) (n : ℕ) (p : V × V) :
    p ∈ joint (doubleMap A) (lift A) t y (n+1) ↔
    A p.2 = t • p.2 ∧ p.1 = y • p.2 := by
  rw [generalized (good_double A) (reduced_double ha) hc hy, joint_first hc]

end TwinCurve
