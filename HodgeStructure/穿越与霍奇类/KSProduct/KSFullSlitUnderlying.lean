import KSFullSlitFunctor

namespace KSSlit
open CategoryTheory Opposite KSOctet KSFlex
open scoped Matrix Manifold ContDiff
noncomputable section

open CategoryTheory.Limits
abbrev underlying := SheafOfModules.toSheaf.{0} KSOctet.analytic
abbrev forgetModules := SheafOfModules.forget.{0} KSOctet.analytic
abbrev sheafify := PresheafOfModules.sheafification.{0} (R:=KSOctet.analytic)
  (𝟙 KSOctet.analytic.obj)

theorem additiveColimit {J : Type} [SmallCategory J] (K : J ⥤ Sheaves) :
    PreservesColimit K underlying := by
  let S := K ⋙ forgetModules
  have h : K ≅ S ⋙ sheafify :=
    Functor.isoWhiskerLeft K (asIso
      (PresheafOfModules.sheafificationAdjunction (R:=KSOctet.analytic)
        (𝟙 KSOctet.analytic.obj)).counit).symm
  let : PreservesColimit S (sheafify ⋙ underlying) :=
    inferInstanceAs (PreservesColimit S
      (PresheafOfModules.toPresheaf _ ⋙ presheafToSheaf _ AddCommGrpCat.{0}))
  let : PreservesColimit (S ⋙ sheafify) underlying := KSValuation.second S sheafify underlying
  exact preservesColimit_of_iso_diagram underlying h.symm

instance finiteAdditive : PreservesFiniteColimits underlying where
  preservesFiniteColimits _ _ _ := ⟨fun {K} => additiveColimit K⟩


instance allAdditive {J : Type} [SmallCategory J] :
    PreservesColimitsOfShape J underlying := ⟨fun {K} => additiveColimit K⟩

end
end KSSlit