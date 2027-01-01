import TwiceRootCore

namespace TwiceRoot

variable {K F V X : Type*} [Field K] [AddCommGroup F] [Module K F]
    [AddCommGroup V] [Module K V] [AddCommGroup X] [Module K X]
    {s : (F × F) →ₗ[K] V} {p : V →ₗ[K] X} {i : F →ₗ[K] X}

theorem fill [FiniteDimensional K F] [FiniteDimensional K V] (h : Reads s p i)
    (upper : Module.finrank K V ≤ 2 * Module.finrank K F) :
    Function.Bijective s := by
  have e : Module.finrank K (F × F) = Module.finrank K V := by
    rw [Module.finrank_prod, ← two_mul]
    exact le_antisymm (twice h) upper
  have j := inject h
  exact ⟨j,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mp j⟩

theorem image (h : Reads s p i) (surj : Function.Surjective s) :
    p.range = i.range := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    obtain ⟨⟨x,y⟩,rfl⟩ := surj v
    exact ⟨x,(h.read _ _).symm⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨s (x,0),h.read _ _⟩

theorem invisible (h : Reads s p i) (surj : Function.Surjective s) (v : V) :
    p v = 0 ↔ ∃! y : F, s (0,y) = v := by
  constructor
  · obtain ⟨⟨x,y⟩,rfl⟩ := surj v
    rw [h.read]
    intro e
    have x0 := h.independent (e.trans (map_zero i).symm)
    subst x
    exact ⟨y,rfl,fun _ eq => congrArg Prod.snd (inject h eq)⟩
  · rintro ⟨y,rfl,_⟩
    exact (h.read _ _).trans (map_zero _)

end TwiceRoot
