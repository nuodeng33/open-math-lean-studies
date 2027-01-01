import SpecialFiberPolar

namespace SpecialFiber

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {A : Submodule K V}
variable {U : Type*} [AddCommGroup U] [Module K U]
variable {U' V' : Type*} [AddCommGroup U'] [AddCommGroup V'] [Module K U'] [Module K V']
variable {a : Cut K U V} {b : Cut K U' V'}

theorem through_local (f g : Arrow a b) (D : V →ₗ[K] U')
    (hD : ∀ y ∈ a.high, D y ∈ b.low)
    (hx : ∀ x, f.t (a.link x) - g.t (a.link x) = b.link (D (a.link x))) :
    send f = send g := by
  apply LinearMap.ext
  intro z
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective (hidden a) z
  apply (Submodule.Quotient.eq (hidden b)).mpr
  obtain ⟨⟨x,h⟩,hy⟩ := y.property
  refine ⟨D y.val,hD _ hy,?_⟩
  change b.link (D y.val) = f.t y.val - g.t y.val
  rw [← h,hx]

theorem zero_local (f : Arrow a b) (D : V →ₗ[K] U')
    (hD : ∀ y ∈ a.high, D y ∈ b.low)
    (hx : ∀ x, f.t (a.link x) = b.link (D (a.link x))) : send f = 0 := by
  apply LinearMap.ext
  intro z
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective (hidden a) z
  apply (Submodule.Quotient.mk_eq_zero (hidden b)).mpr
  obtain ⟨⟨x,h⟩,hy⟩ := y.property
  refine ⟨D y.val,hD _ hy,?_⟩
  change b.link (D y.val) = f.t y.val
  rw [← h,hx]

end SpecialFiber
