import KSFullHitSummands

namespace KSHit
open KSKoszul KSSlot
open scoped Matrix Manifold ContDiff
noncomputable section

open KSLevel (Weight Hom)
variable {M N P Q : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
  [AddCommGroup P] [AddCommGroup Q] {I J : Type}
variable {A : Weight M} {D : M →+ M} {E : N →+ N} {F : M →+ N}

variable [Module ℂ P]

theorem changeChart {W : Weight P} {L : P →+ P} {K : Q →+ Q}
    {f : P →+ M} {u : M →+ P} {g : N →+ Q} {v : Q →+ N}
    (a : KSPorts.Admissible L D f u) (b : KSPorts.Admissible E K g v)
    (r : Hom A W 0 u) (h : sees A D E F) :
    sees W L K (KSPorts.across f g F) := by
  obtain ⟨i,x,t,q,p⟩ := h
  have y := r.degree i _ t
  rw [add_zero] at y
  refine ⟨i,_,y,?_,?_⟩
  · rw [a.reverse.law x,q,map_zero]
  rintro ⟨w,l⟩
  change K w = g (F (f (u x))) at l
  have c := congrArg v l
  rw [a.right,b.left,←b.reverse.law w] at c
  exact p ⟨_,c⟩

theorem factors {W : Weight P} {L : P →+ P} {f : M →+ P} {g : P →+ N}
    (a : KSLane.signed D L f) (b : KSLane.signed L E g)
    (r : Hom A W 1 f) (p : sees A D E (g.comp f)) :
    sees A D L f ∧ sees W L E g := by
  obtain ⟨i,x,t,q,p⟩ := p
  have w := a x
  rw [q,map_zero,add_zero] at w
  refine ⟨⟨i,x,t,q,?_⟩,⟨i+1,f x,r.degree _ _ t,w,p⟩⟩
  rintro ⟨y,l⟩
  have c := b y
  rw [l] at c
  exact p ⟨-g y,by rw [map_neg]; exact (eq_neg_of_add_eq_zero_right c).symm⟩

end
end KSHit