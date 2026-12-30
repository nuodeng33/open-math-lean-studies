import RelayUniform

open Module LinearMap
noncomputable section
namespace Relay

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

variable {B : Form K V} {G : Form K W} {C : V →ₗ[K] W} {D : W →ₗ[K] V}


theorem zero_iff (adj : dual B G C D) (x : V) :
    D (C x) = 0 ↔ C x = 0 := by
  constructor
  · intro e
    by_contra h
    apply seen adj h
    rw [comp_apply,e,B.van]
  · intro e
    rw [e,map_zero]

theorem same (adj : dual B G C D) {x y : V}
    (h : D (C x) = D (C y)) : C x = C y := by
  have hw : D (C (x-y)) = 0 := by rw [map_sub,map_sub,h,sub_self]
  exact sub_eq_zero.mp (by simpa only [map_sub] using (zero_iff adj _).mp hw)

theorem preserve [FiniteDimensional K V] (adj : dual B G C D) :
    ∃ u ∈ powers (D.comp C), ∀ x, C (u (D (C x))) = C x := by
  obtain ⟨u,hu,h⟩ := common (normal adj)
  refine ⟨u,hu,fun x => same adj ?_⟩
  change D.comp C (u (D.comp C x)) = D.comp C x
  rw [swap _ _ hu,h]

end Relay
end
