import KSFullSiteTerms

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
    {f : V → M →+ N} (m : KSSections.Map S T A B d f) (n : intertwines F G f)

def arrow (i : ℤ) :
    term k a i ⟶ term k b (i+d) where
  val :=
    { app := fun O => by
        let w := ModuleCat.ofHom (R:=↥(functions (unop O)))
          (X:=↥(fixed k (unop O) a i)) (Y:=↥(fixed k (unop O) b (i+d)))
          (send a b m n k (unop O) i)
        exact w
      naturality := by
        intro O L u
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact (KSDown.natural a b m n u.unop.le x).symm }

theorem arrowOn (Ω : Domain) (i : ℤ) :
    ((arrow k a b m n i).val.app (op Ω)).hom=send a b m n k Ω i := rfl

def graded (e : i+d=j) : term k a i ⟶ term k b j :=
  e ▸ arrow k a b m n i

theorem gradedSelf (i : ℤ) :
    graded k a b m n (show i+d=i+d from rfl)=arrow k a b m n i := rfl

end
end KSSite