import KSFullArrowIndividual

namespace KSSingle
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
open KSUnary

variable {M : Type} [AddCommGroup M]
variable {N : Type} [AddCommGroup N]

structure Pull (E : Pair M) (F : Pair N) where
  label : Δ →+ Δ
  term : M →+ N
  agrees : ∀ a x, term (E.move (label a) x) = F.move a (term x)
  l : ∀ x, term (E.l x) = F.l (term x)
  r : ∀ x, term (E.r x) = F.r (term x)

variable {E : Pair M} {F : Pair N}

def Pull.apply (p : Pull E F) (x : Arrow E) : Arrow F where
  a := p.term x.a
  b u := p.term (x.b (p.label u))
  c u := p.term (x.c (p.label u))
  d u v := p.term (x.d (p.label u) (p.label v))
  one := by
    intro u
    rw [←p.l,←p.r,←map_add,x.one,map_sub,p.agrees]
  two := by
    intro u v
    rw [←p.r,←map_neg,x.two,Action.one,Action.one,map_add,map_sub,p.agrees,map_add]
  three := by
    intro u v
    rw [←p.l,x.three,Action.one,Action.one,map_add,map_sub,p.agrees,map_add]
  four := by
    intro u v w
    have e := congrArg p.term (x.four (p.label u) (p.label v) (p.label w))
    simp only [Action.two,map_sub,map_add,p.agrees,map_zero] at e
    simp only [Action.two,map_add]
    exact e

theorem reflect (p : Pull E F) {x : M} (h : F.nonzero (p.term x)) : E.nonzero x := by
  rintro ⟨v,w,e⟩
  exact h ⟨p.term v,p.term w,by rw [←p.l,←p.r,←map_add,e]⟩

end
end KSSingle