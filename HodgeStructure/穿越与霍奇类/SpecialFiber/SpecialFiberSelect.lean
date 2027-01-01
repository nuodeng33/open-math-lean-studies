import SpecialFiberFactor

namespace SpecialFiber

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {A : Submodule K V}
variable {U : Type*} [AddCommGroup U] [Module K U]
variable {U' V' : Type*} [AddCommGroup U'] [AddCommGroup V'] [Module K U'] [Module K V']
variable {a : Cut K U V} {b : Cut K U' V'}

structure Arrow (a : Cut K U V) (b : Cut K U' V') where
  s : U →ₗ[K] U'
  t : V →ₗ[K] V'
  comm : ∀ x, t (a.link x) = b.link (s x)
  hs : ∀ x ∈ a.low, s x ∈ b.low
  ht : ∀ y ∈ a.high, t y ∈ b.high

variable (f : Arrow a b)

theorem to_space {y : V} (hy : y ∈ space a) : f.t y ∈ space b := by
  obtain ⟨⟨x,hx⟩,hh⟩ := hy
  exact ⟨⟨f.s x, by rw [← f.comm,hx]⟩,f.ht y hh⟩

def step : space a →ₗ[K] space b :=
  (f.t.comp (space a).subtype).codRestrict (space b) fun y => to_space f y.property

theorem to_hidden : hidden a ≤ (hidden b).comap (step f) := by
  intro y hy
  obtain ⟨x,hx,h⟩ := hy
  refine ⟨f.s x,f.hs x hx,?_⟩
  change b.link (f.s x) = f.t y.val
  rw [← f.comm,h]
  rfl

def send : (space a ⧸ hidden a) →ₗ[K] (space b ⧸ hidden b) :=
  (hidden a).mapQ (hidden b) (step f) (to_hidden f)

theorem send_mk (y : space a) :
    send f ((hidden a).mkQ y) = (hidden b).mkQ (step f y) := rfl

end SpecialFiber
