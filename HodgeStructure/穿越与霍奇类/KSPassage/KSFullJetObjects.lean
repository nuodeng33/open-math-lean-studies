import KSFullBladeLevels
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.KProjective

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

abbrev Cat (p : V) := ModuleCat.{0} (R p)
abbrev Object (p : V) := CochainComplex (Cat p) ℤ

def terms (p : V) (S : Model M) (A : Weight M) (i : ℤ) : Cat p :=
  ModuleCat.of (R p) (piece p S A i)

def diff (p : V) (i : ℤ) : terms p S A i ⟶ terms p S A (i+1) :=
  ModuleCat.ofHom (send (KSSections.moves u) rfl p)

theorem squared (p : V) (i : ℤ) : diff u p i ≫ diff u p (i+1)=0 := by
  apply ModuleCat.hom_ext
  exact compositeZero (KSSections.moves u) (KSSections.moves u) rfl rfl
    (fun z => (u.graded z).closed) p

def stalk (p : V) : Object p :=
  CochainComplex.of (terms p S A) (diff u p) (squared u p)

theorem derivative (p : V) (e : i+1=j) :
    (stalk u p).d i j=ModuleCat.ofHom (send (KSSections.moves u) e p) := by
  subst j
  exact CochainComplex.of_d (terms p S A) (diff u p) i

theorem bounded {b : ℤ} (h : KSBlade.bounded A b) (p : V) :
    (stalk u p).IsStrictlyLE b := by
  apply (CochainComplex.isStrictlyLE_iff _ _).mpr
  intro j e
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact ⟨fun x y => (KSBlade.bottom h e x).trans (KSBlade.bottom h e y).symm⟩

theorem projective (p : V) (A : Weight M) (i : ℤ) :
    Projective (terms p (simple M) A i) :=
  ModuleCat.projective_of_free (KSBlade.chosen p A i)

theorem qualified (a : KSSections.Complex (simple M) A X) {b : ℤ} (h : KSBlade.bounded A b)
    (p : V) : (stalk a p).IsKProjective := by
  let : (stalk a p).IsStrictlyLE b := bounded a h p
  let : ∀ i, Projective ((stalk a p).X i) := projective p A
  exact CochainComplex.isKProjective_of_projective (stalk a p) b

end
end KSJet