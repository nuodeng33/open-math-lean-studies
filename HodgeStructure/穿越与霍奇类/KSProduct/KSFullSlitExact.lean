import KSFullSlitUnderlying

namespace KSSlit
open CategoryTheory Opposite KSOctet KSFlex
open scoped Matrix Manifold ContDiff
noncomputable section

open TopCat.Presheaf (stalk germ)
open CategoryTheory.Limits
variable {R : Type} [CommRing R] {z : space}
    (φ : R →+* Local z) {Ω Ψ : Opened}

theorem limits : PreservesFiniteLimits (atLift φ) := by
  let : PreservesFiniteLimits (additive z) :=
    let := KSValuation.topLimits (X:=space) z
    comp_preservesFiniteLimits underlying
      (TopCat.Sheaf.forget AddCommGrpCat.{0} space ⋙ TopCat.Presheaf.stalkFunctor (X:=space) AddCommGrpCat.{0} z)
  let : PreservesFiniteLimits (atLift φ ⋙ forget₂ _ AddCommGrpCat.{0}) :=
    preservesFiniteLimits_of_natIso (forgetIso φ).symm
  exact preservesFiniteLimits_of_reflects_of_preserves _ (forget₂ _ AddCommGrpCat.{0})

theorem topSums {X : TopCat.{0}} (x : X) {J : Type} [SmallCategory J] :
    PreservesColimitsOfShape J (TopCat.Sheaf.forget AddCommGrpCat.{0} X ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x) := by
  infer_instance

theorem colimits (J : Type) [SmallCategory J] : PreservesColimitsOfShape J (atLift φ) := by
  let : PreservesColimitsOfShape J (additive z) :=
    let := topSums (X:=space) (J:=J) z
    comp_preservesColimitsOfShape underlying
      (TopCat.Sheaf.forget AddCommGrpCat.{0} space ⋙ TopCat.Presheaf.stalkFunctor (X:=space) AddCommGrpCat.{0} z)
  let : PreservesColimitsOfShape J (atLift φ ⋙ forget₂ _ AddCommGrpCat.{0}) :=
    preservesColimitsOfShape_of_natIso (forgetIso φ).symm
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (forget₂ _ AddCommGrpCat.{0})

scoped instance finiteLimits : PreservesFiniteLimits (atLift φ) := limits φ
scoped instance finiteColimits : PreservesFiniteColimits (atLift φ) where
  preservesFiniteColimits J _ _ := colimits φ J

end
end KSSlit