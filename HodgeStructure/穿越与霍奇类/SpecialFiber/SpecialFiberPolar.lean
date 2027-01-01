import SpecialFiberSelect

namespace SpecialFiber

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {A : Submodule K V}
variable {U : Type*} [AddCommGroup U] [Module K U]
variable {U' V' : Type*} [AddCommGroup U'] [AddCommGroup V'] [Module K U'] [Module K V']
variable {a : Cut K U V} {b : Cut K U' V'}

variable {U'' V'' : Type*} [AddCommGroup U''] [AddCommGroup V''] [Module K U''] [Module K V'']
    {d : Cut K U'' V''}

def compose (g : Arrow b d) (f : Arrow a b) : Arrow a d where
  s := g.s.comp f.s
  t := g.t.comp f.t
  comm x := by rw [comp_apply,comp_apply,f.comm,g.comm]
  hs _ hx := g.hs _ (f.hs _ hx)
  ht _ hy := g.ht _ (f.ht _ hy)

theorem send_comp (g : Arrow b d) (f : Arrow a b) :
    send (compose g f) = (send g).comp (send f) := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective (hidden a) x
  rfl

def same (a : Cut K U V) : Arrow a a where
  s := LinearMap.id
  t := LinearMap.id
  comm _ := rfl
  hs _ hx := hx
  ht _ hy := hy

theorem send_id : send (same a) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective (hidden a) x
  rfl

end SpecialFiber
