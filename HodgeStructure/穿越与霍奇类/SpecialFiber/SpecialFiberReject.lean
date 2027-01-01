import SpecialFiberGate

namespace SpecialFiber

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {A : Submodule K V}
variable {U : Type*} [AddCommGroup U] [Module K U]
variable {U' V' : Type*} [AddCommGroup U'] [AddCommGroup V'] [Module K U'] [Module K V']
variable {a : Cut K U V} {b : Cut K U' V'}

abbrev Gap (a : Cut K U V) := (space a ⧸ hidden a)

def Full (a : Cut K U V) : Prop := ∀ y : space a, ∃ x ∈ a.low, a.link x = y.val

theorem full_iff (a : Cut K U V) : Full a ↔ ∀ z : Gap a, z = 0 := by
  constructor
  · intro h z
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective (hidden a) z
    exact (criterion a y).mpr (h y)
  · intro h y
    exact (criterion a y).mp (h _)

theorem vanish_in (h : Full b) (f : Arrow a b) : send f = 0 := by
  apply LinearMap.ext
  intro z
  exact (full_iff b).mp h _

theorem canon (h : a.link = 0) : Full a := by
  intro z
  obtain ⟨x,hx⟩ := z.property.1
  exact ⟨0,a.low.zero_mem,by rw [← hx,h]; rfl⟩

theorem retract (f : Arrow a b) (g : Arrow b a)
    (hs : (send g).comp (send f) = LinearMap.id) (h : Full b) : Full a := by
  rw [vanish_in h f,comp_zero] at hs
  apply (full_iff a).mpr
  intro z
  exact (congrArg (fun t : Module.End K (Gap a) => t z) hs).symm

end SpecialFiber
