import KSFullConductorInvert

namespace KSConductor
open CategoryTheory Opposite KSProjection KSDown KSSite KSValuation
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSRegular (Model)
open TopologicalSpace (Opens)
open KSTranslate (Transport intertwines)
open KSLevel (Weight)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {S : Model M} {T : Model N} {U : Model P}
    {A : Weight M} {B : Weight N} {C : Weight P}
    {Ω Ψ : Domain} {O : Open}
    {X : V → M →+ M} {Y : V → N →+ N} {F : Transport M} {G : Transport N}
    {i j d : ℤ}

open KSStem (coefficient down)
open KSPin (piece R)
variable (k : Fin 6) (p : V) (a : Stage S A X F) (b : Stage T B Y G)

variable {f : V → M →+ N} (m : KSSections.Map S T A B d f) (n : intertwines F G f)

theorem naturality (e : i+d=j) :
    (equiv k p a i).hom ≫ (atLift k p).map (graded k a b m n e) =
      ModuleCat.ofHom (KSPin.send m e p) ≫ (equiv k p b j).hom := by
  subst j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨O,h,t,rfl⟩ := KSStem.onBase k a x
  change act k p (arrow k a b m n i) ((equiv k p a i).hom (down k h t)) =
    (equiv k p b (i+d)).hom (KSPin.send m rfl p (down k h t))
  erw [fromGerm,atGerm k p (arrow k a b m n i) h t,←KSStem.commute (a:=a) (b:=b) m n h t,fromGerm]
  rfl

abbrev mapped := (atLift k p).mapHomologicalComplex (ComplexShape.up ℤ)

def identify :
    KSJet.stalk a.space p ≅ (mapped k p).obj (object k a) :=
  HomologicalComplex.Hom.isoOfComponents (equiv k p a) (by
    intro l j e
    change l+1=j at e
    change (equiv k p a l).hom ≫ (atLift k p).map ((object k a).d l j)=
      (KSJet.stalk a.space p).d l j ≫ (equiv k p a j).hom
    rw [diffOf k a e,KSJet.derivative a.space p e]
    exact naturality k p a a (KSSections.moves a.space) a.equiv.chain e)

end
end KSConductor