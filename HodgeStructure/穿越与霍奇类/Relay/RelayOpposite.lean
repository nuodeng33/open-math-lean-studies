import RelayRead

open Module LinearMap
noncomputable section
namespace Relay

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

variable {B : Form K V} {G : Form K W} {C : V →ₗ[K] W} {D : W →ₗ[K] V}


theorem single [FiniteDimensional K V] (adj : dual B G C D)
    (x : V) (test : C x ≠ 0) :
    ∃ u ∈ powers (D.comp C), ∃ z : V, z ≠ 0 ∧ B.b x z ≠ 0 ∧
       C z = C x ∧ u (D (C z)) = z := by
  obtain ⟨u,hu,e⟩ := recover adj
  obtain ⟨h,t,_,a⟩ := e x
  exact ⟨u,hu,_,(a test).1,(a test).2,h,t⟩

theorem silent [FiniteDimensional K V] (adj : dual B G C D)
    (closed : Set V) (x : V) (perp : ∀ y ∈ closed, B.b x y = 0)
    (success : ∀ u ∈ powers (D.comp C), ∀ z : V, C z = C x →
      u (D (C z)) = z → z ∈ closed) :
    C x = 0 := by
  by_contra test
  obtain ⟨u,hu,z,_,hz,r,h⟩ := single adj x test
  exact hz (perp z (success u hu z r h))

end Relay
end
