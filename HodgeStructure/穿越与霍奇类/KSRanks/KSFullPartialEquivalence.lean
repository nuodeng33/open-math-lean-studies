import KSFullPartialIdentity

namespace KSPartial
open CategoryTheory Filter Topology KSPin
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSJet (stalk)
open KSRegular (Model)
open KSLevel (Weight)
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {S : Model M} {T : Model N} {A : Weight M} {B : Weight N}
    {X : V → M →+ M} {Y : V → N →+ N} {p : V}

variable (u : KSSections.Complex S A X) (v : KSSections.Complex T B Y)
    (r : Retract p S A X T B Y)

def homotopy : Homotopy (𝟙 (stalk u p)) (collapse u v r ≫ includeFirst u v r) where
  hom := KSLocalMove.lower u r.homotopy
  zero i j h := by
    change ¬j+1=i at h
    erw [KSLocalMove.lower,dite_eq_right h]
  comm i := by
    have s : i-1+1=i := by omega
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i+1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i-1) i from s),
      HomologicalComplex.id_f,KSJet.derivative u p rfl,KSJet.derivative u p s]
    erw [KSLocalMove.lower,dite_eq_left rfl,KSLocalMove.lower,dite_eq_left s]
    apply ModuleCat.hom_ext
    exact equation u r i

def equivalence : HomotopyEquiv (stalk u p) (stalk v p) where
  hom := collapse u v r
  inv := includeFirst u v r
  homotopyHomInvId := (homotopy u v r).symm
  homotopyInvHomId := Homotopy.ofEq (right u v r)

def actual : HomotopyEquiv (stalk u p) (stalk (r.ordinary u) p) :=
  equivalence u _ r

end
end KSPartial