import SpecialFiberWindow

namespace SpecialFiber

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {A : Submodule K V}
variable {U : Type*} [AddCommGroup U] [Module K U]
variable {U' V' : Type*} [AddCommGroup U'] [AddCommGroup V'] [Module K U'] [Module K V']
variable {a : Cut K U V} {b : Cut K U' V'}

variable {U'' V'' : Type*} [AddCommGroup U''] [AddCommGroup V''] [Module K U''] [Module K V'']
    {d : Cut K U'' V''}

theorem pull_back (f : Arrow a b) (g : Arrow b a) (c : K) (hc : c ≠ 0)
    (hs : (send g).comp (send f) = c • LinearMap.id)
    (e : Arrow a a) (e' : Arrow b b)
    (equal : send (compose f e) = send (compose e' f))
    (x : Arrow b d) (y : Arrow d b) (h : Full d)
    (he : send e' * send e' = send e')
    {n : ℕ} (hx : (send e' - send (compose y x))^n = 0) : send e = 0 :=
  after_change f g c hc hs e e' equal (through e' x y h he hx)

end SpecialFiber
