import KSFullCoveringCertified

namespace KSTranslate
open KSRegular
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSPlane (Δ shift)
open KSLevel (Weight Hom)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {I : Type} [AddCommGroup I]

abbrev Transport (M : Type) [AddCommGroup M] := Δ → V → M →+ M

structure Action (F : Transport M) : Prop where
  start : ∀ z x, F 0 z x=x
  comp : ∀ a b z x, F (a+b) z x=F b (shift a z) (F a z x)

variable {F : Transport M} {G : Transport N} {H : Transport P}

omit [Module ℂ M] in
theorem Action.inverse (h : Action F) (a : Δ) (z : V) (x : M) :
    F (-a) (shift a z) (F a z x)=x := by rw [←h.comp,add_neg_cancel,h.start]

def intertwines (F : Transport M) (G : Transport N) (f : V → M →+ N) :=
  ∀ a z x, G a z (f z x)=f (shift a z) (F a z x)

omit [Module ℂ M] [Module ℂ N] [Module ℂ P] in
theorem intertwines.comp {f : V → M →+ N} {g : V → N →+ P}
    (a : intertwines F G f) (b : intertwines G H g) :
    intertwines F H (fun z => (g z).comp (f z)) := by
  intro u z x
  simp only [AddMonoidHom.comp_apply,b u z,a u z]

structure Valid (S : Model M) (A : Weight M) (D : V → M →+ M) (F : Transport M) : Prop where
  data : Action F
  hol : ∀ a, Morph S S (F a)
  grade : ∀ a z, Hom A A 0 (F a z)
  chain : intertwines F F D

end
end KSTranslate