import SpecialFiberCompare

namespace SpecialFiber

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {A : Submodule K V}
variable {U : Type*} [AddCommGroup U] [Module K U]

structure Cut (K U V : Type*) [Field K] [AddCommGroup U] [AddCommGroup V]
    [Module K U] [Module K V] where
  low : Submodule K U
  high : Submodule K V
  link : U →ₗ[K] V
  preserve : ∀ x ∈ low, link x ∈ high

variable (a : Cut K U V)

def space := a.link.range ⊓ a.high

def visible := a.low.map a.link

def hidden := (visible a).comap (space a).subtype

theorem entry (u : U) (h : a.link u ∈ a.high) : a.link u ∈ space a :=
  ⟨⟨u,rfl⟩,h⟩

theorem visible_le : visible a ≤ space a := by
  rintro _ ⟨x,hx,rfl⟩
  exact entry a x (a.preserve x hx)

theorem criterion (y : space a) :
    (hidden a).mkQ y = 0 ↔ ∃ x ∈ a.low, a.link x = y.val :=
  Submodule.Quotient.mk_eq_zero _

end SpecialFiber
