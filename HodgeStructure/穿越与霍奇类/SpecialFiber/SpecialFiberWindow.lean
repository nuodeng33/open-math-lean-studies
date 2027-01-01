import SpecialFiberThrough

namespace SpecialFiber

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {A : Submodule K V}
variable {U : Type*} [AddCommGroup U] [Module K U]
variable {U' V' : Type*} [AddCommGroup U'] [AddCommGroup V'] [Module K U'] [Module K V']
variable {a : Cut K U V} {b : Cut K U' V'}

theorem faithful_in (f : Arrow a b) (g : Arrow b a) (c : K) (hc : c ≠ 0)
    (hs : (send g).comp (send f) = c • LinearMap.id) (hb : Full b) : Full a := by
  apply (full_iff _).mpr
  intro z
  apply scaled f g c hc hs
  rw [vanish_in hb f,LinearMap.zero_apply,LinearMap.zero_apply]

theorem after_change (f : Arrow a b) (g : Arrow b a) (c : K) (hc : c ≠ 0)
    (hs : (send g).comp (send f) = c • LinearMap.id)
    (e : Arrow a a) (e' : Arrow b b)
    (equal : send (compose f e) = send (compose e' f)) (hz : send e' = 0) :
    send e = 0 := by
  rw [send_comp,send_comp,hz,zero_comp] at equal
  apply LinearMap.ext
  intro z
  apply scaled f g c hc hs
  change (send f).comp (send e) z = send f (0 : Gap a)
  rw [equal,map_zero,LinearMap.zero_apply]

end SpecialFiber
