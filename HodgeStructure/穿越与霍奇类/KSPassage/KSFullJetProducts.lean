import KSFullJetLocalization

namespace KSJet
open CategoryTheory CochainComplex.HomComplex KSPin
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSRegular (Model simple each)
open KSLevel (Weight)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {S : Model M} {T : Model N} {U : Model P}
    {A : Weight M} {B : Weight N} {C : Weight P}
    {p : V} {i j d : ℤ}

variable {X : V → M →+ M} {Y : V → N →+ N} {Z : V → P →+ P}
    {F : V → M →+ N} {G : V → N →+ P}
    (u : KSSections.Complex S A X) (v : KSSections.Complex T B Y)
    (w : KSSections.Complex U C Z)

variable (a : KSSections.Map S T A B 1 F) (e : ∀ z, KSLane.signed (X z) (Y z) (F z))
    (b : KSSections.Map T U B C 1 G) (m : ∀ z, KSLane.signed (Y z) (Z z) (G z))
open DerivedCategory
variable (p : V) [HasDerivedCategory.{1} (Cat p)]

def arrow : ShiftedHom (Q.obj (stalk u p)) (Q.obj (stalk v p)) 1 :=
  represented (cycle u v a e p)

def two : ShiftedHom (Q.obj (stalk u p)) (Q.obj (stalk w p)) 2 :=
  ShiftedHom.comp (arrow u v a e p) (arrow v w b m p) (by decide)

theorem identified : two u v w a e b m p=represented (composite u v w a e b m p) :=
  yoneda (cycle u v a e p) (cycle v w b m p)

theorem necessary (h : two u v w a e b m p≠0) :
    arrow u v a e p≠0 ∧ arrow v w b m p≠0 :=
  factors (cycle u v a e p) (cycle v w b m p)
    (fun t => h ((identified u v w a e b m p).trans t))

end
end KSJet