import KSFullDownStage

namespace KSDown
open KSProjection KSInvariant KSRegular KSTranslate
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSPlane (Δ shift)
open KSSections (Open degree)
open KSLevel (Weight)
open KSPatch (D)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {k : Fin 6} {Ω Ψ Θ : Domain} {U : Open}
    {S : Model M} {T : Model N} {R : Model P} {i j d : ℤ}
    {A : Weight M} {B : Weight N} {C : Weight P}
    {X : V → M →+ M} {Y : V → N →+ N} {Z : V → P →+ P}
    {F : Transport M} {G : Transport N} {H : Transport P}

variable {u : Stage S A X F}

def restrict (h : Ω ≤ Ψ) (f : fixed k Ψ u i) : fixed k Ω u i :=
  ⟨KSSections.restrict (upper k h) f.val,by
    intro a x
    exact f.property a ⟨x.val,upper k h x.property⟩⟩

theorem identity (f : fixed k Ω u i) : restrict le_rfl f=f := rfl

theorem composite (h : Ω ≤ Ψ) (e : Ψ ≤ Θ) (f : fixed k Θ u i) :
    restrict h (restrict e f)=restrict (h.trans e) f := rfl

theorem linear (h : Ω ≤ Ψ) (a : functions Ψ) (f : fixed k Ψ u i) :
    restrict h (a • f) = cut h a • restrict h f := rfl

theorem adds (h : Ω ≤ Ψ) (f g : fixed k Ψ u i) :
    restrict h (f+g) = restrict h f + restrict h g := rfl

def shrinks (k : Fin 6) (h : Ω ≤ Ψ) (u : Stage S A X F) (i : ℤ) :
    fixed k Ψ u i →ₛₗ[cut h] fixed k Ω u i where
  toFun := restrict h
  map_add' := adds h
  map_smul' := linear h

end
end KSDown