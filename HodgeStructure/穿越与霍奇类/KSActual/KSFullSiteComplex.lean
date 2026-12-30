import KSFullSiteArrows

namespace KSSite
open CategoryTheory Opposite KSProjection KSInvariant KSDown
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
    {k : Fin 6} {Ω Ψ : Domain} {O : Open}
    {X : V → M →+ M} {Y : V → N →+ N} {F : Transport M} {G : Transport N}
    {p : V} {i j d : ℤ}

variable (k : Fin 6) (a : Stage S A X F) (b : Stage T B Y G)

def diff (i : ℤ) : term k a i ⟶ term k a (i+1) :=
  arrow k a a (KSSections.moves a.space) a.equiv.chain i

theorem sq (i : ℤ) : diff k a i ≫ diff k a (i+1)=0 := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro O
  apply ModuleCat.hom_ext
  exact square a k (unop O) i

def object : CochainComplex Sheaves ℤ :=
  CochainComplex.of (term k a) (diff k a) (sq k a)

theorem diffOf (e : i+1=j) :
    (object k a).d i j=graded k a a (KSSections.moves a.space) a.equiv.chain e := by
  subst j
  exact CochainComplex.of_d (term k a) (diff k a) i

theorem mapOf {f g : term k a i ⟶ term k b j}
    (h : ∀ Ω : Domain, (f.val.app (op Ω)).hom=(g.val.app (op Ω)).hom) :
    f=g := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro O
  exact ModuleCat.hom_ext (h (unop O))

end
end KSSite