import KSFullValuationFunctor

namespace KSValuation
open CategoryTheory Opposite KSProjection KSInvariant KSSite
open scoped Matrix Manifold ContDiff
noncomputable section

open CategoryTheory.Limits

theorem second {A B C J : Type*} [Category A] [Category B] [Category C] [Category J]
    (D : J ⥤ A) (F : A ⥤ B) (G : B ⥤ C)
    [HasColimit D] [PreservesColimit D F] [PreservesColimit D (F ⋙ G)] :
    PreservesColimit (D ⋙ F) G :=
  preservesColimit_of_preserves_colimit_cocone
    (isColimitOfPreserves F (colimit.isColimit D))
    (isColimitOfPreserves (F ⋙ G) (colimit.isColimit D))

abbrev underlying := SheafOfModules.toSheaf.{0} KSSite.analytic
abbrev forgetModules := SheafOfModules.forget.{0} KSSite.analytic
abbrev sheafify := PresheafOfModules.sheafification.{0} (R:=KSSite.analytic)
  (𝟙 KSSite.analytic.obj)

theorem additiveColimit {J : Type} [SmallCategory J] (K : J ⥤ Sheaves) :
    PreservesColimit K underlying := by
  let S := K ⋙ forgetModules
  have h : K ≅ S ⋙ sheafify :=
    Functor.isoWhiskerLeft K (asIso
      (PresheafOfModules.sheafificationAdjunction (R:=KSSite.analytic)
        (𝟙 KSSite.analytic.obj)).counit).symm
  let : PreservesColimit S (sheafify ⋙ underlying) :=
    inferInstanceAs (PreservesColimit S
      (PresheafOfModules.toPresheaf _ ⋙ presheafToSheaf _ AddCommGrpCat.{0}))
  let : PreservesColimit (S ⋙ sheafify) underlying := second S sheafify underlying
  exact preservesColimit_of_iso_diagram underlying h.symm

instance finiteAdditive : PreservesFiniteColimits underlying where
  preservesFiniteColimits _ _ _ := ⟨fun {K} => additiveColimit K⟩

end
end KSValuation