import TwinCurveBase

namespace TwinCurve

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem duplicates (A : Module.End K V) : Function.Bijective (doubleMap A) ↔
    Function.Bijective A := by
  constructor
  · rintro ⟨hi,hs⟩
    constructor
    · intro x y h
      have he : doubleMap A (x,0) = doubleMap A (y,0) := by rw [double_eq,double_eq,h]
      exact congrArg Prod.fst (hi he)
    · intro y
      obtain ⟨x,hx⟩ := hs (y,0)
      exact ⟨x.1,congrArg Prod.fst hx⟩
  rintro ⟨hi,hs⟩
  constructor
  · intro p q h
    rw [double_eq,double_eq,Prod.mk.injEq] at h
    exact Prod.ext (hi h.1) (hi h.2)
  rintro ⟨x,y⟩
  obtain ⟨a,rfl⟩ := hs x
  obtain ⟨b,rfl⟩ := hs y
  exact ⟨(a,b),rfl⟩

theorem exchange (A : Module.End K V) : Commute (doubleMap A) (lift A) := by
  apply LinearMap.ext
  intro p
  simp only [mul_apply_eq_comp,double_eq,lift_eq,cube_eq,map_add]

theorem square (A : Module.End K V) : (lift A)^2 = cubic (doubleMap A) := by
  apply LinearMap.ext
  intro p
  rw [pow_two,mul_apply_eq_comp,lift_eq,lift_eq,cube_eq]
  simp only [double_eq,cube_eq,Prod.mk_add_mk]

end TwinCurve
