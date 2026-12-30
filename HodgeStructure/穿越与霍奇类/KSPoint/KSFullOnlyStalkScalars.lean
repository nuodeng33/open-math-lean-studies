import KSFullPointPlanGrid
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

namespace KSOnlyStalk
open CategoryTheory CategoryTheory.Limits
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOctet (space Sheaves)
open KSFlex (Local)
open KSRectangular (Total Ambient)
open KSJointCuts (stalk)
open scoped KSJointCuts KSOctet KSRealStalk KSSlit
open DerivedCategory
variable {z : space} {R : Type} [CommRing R] (φ : R →+* Local z)

def twoSteps :
    KSAperture.atLift z ⋙ ModuleCat.restrictScalars.{0} φ ≅ KSSlit.atLift φ :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro M N f
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

variable [HasDerivedCategory.{1} (ModuleCat.{0} R)]

def sameDerived :
    stalk z ⋙ (ModuleCat.restrictScalars.{0} φ).mapDerivedCategory ≅
      (KSSlit.atLift φ).mapDerivedCategory :=
  Localization.liftNatIso Q (HomologicalComplex.quasiIso Sheaves (.up ℤ))
    ((KSAperture.atLift z).mapHomologicalComplex (.up ℤ) ⋙
      (ModuleCat.restrictScalars.{0} φ).mapHomologicalComplex (.up ℤ) ⋙ Q)
    ((KSSlit.atLift φ).mapHomologicalComplex (.up ℤ) ⋙ Q) _ _
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.mapHomologicalComplexCompIso (twoSteps φ) (.up ℤ)) _)

theorem detects {X Y : Ambient} (f : X ⟶ Y)
    (a : (KSSlit.atLift φ).mapDerivedCategory.map f≠0) : (stalk z).map f≠0 := by
  intro h
  apply a
  rw [←cancel_epi ((sameDerived φ).hom.app X),←(sameDerived φ).hom.naturality,
    Functor.comp_map,h,Functor.map_zero,zero_comp,comp_zero]

end
end KSOnlyStalk