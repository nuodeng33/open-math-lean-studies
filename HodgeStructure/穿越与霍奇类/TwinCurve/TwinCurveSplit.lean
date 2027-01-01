import TwinCurveOutput

namespace TwinCurve

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem eigen_cubic {A : Module.End K V} {t y : K} {v : V}
    (he : A v = t • v) (hy : y^2 = t^3+t) :
    cubic A v = (y^2) • v := by
  rw [cube_eq, he, map_smul, he, map_smul, map_smul, he, hy]
  module

theorem joint_first {A : Module.End K V} {t y : K} (hy : y^2 = t^3+t) (p : V × V) :
    p ∈ joint (doubleMap A) (lift A) t y 1 ↔ A p.2 = t • p.2 ∧ p.1 = y • p.2 := by
  rw [joint_iff,pow_one,pow_one,ker_iff,ker_iff,double_eq,lift_eq]
  constructor
  · rintro ⟨hx,hh⟩
    exact ⟨congrArg Prod.snd hx,congrArg Prod.snd hh⟩
  rintro ⟨ha,hb⟩
  constructor
  · apply Prod.ext
    · change A p.1 = t • p.1
      rw [hb,map_smul,ha,smul_comm]
    exact ha
  apply Prod.ext
  · change cubic A p.2 = y • p.1
    rw [hb,eigen_cubic ha hy,pow_two,mul_smul]
  exact hb

end TwinCurve
