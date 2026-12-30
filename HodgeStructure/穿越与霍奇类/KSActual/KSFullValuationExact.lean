import KSFullValuationPreserves

namespace KSValuation
open CategoryTheory Opposite KSProjection KSInvariant KSSite
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSStem (coefficient)
open KSPin (R)
open TopCat.Presheaf (stalk germ)
variable (k : Fin 6) (p : V) {Ω Ψ : Domain}

open CategoryTheory.Limits

theorem topLimits {X : TopCat.{0}} (x : X) :
    PreservesFiniteLimits (TopCat.Sheaf.forget AddCommGrpCat.{0} X ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x) := by
  infer_instance

theorem topColimits {X : TopCat.{0}} (x : X) :
    PreservesFiniteColimits (TopCat.Sheaf.forget AddCommGrpCat.{0} X ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x) := by
  infer_instance

theorem limit : PreservesFiniteLimits (atLift k p) := by
  let : PreservesFiniteLimits (additive (planeMap k p)) :=
    let := topLimits (X:=space) (planeMap k p)
    comp_preservesFiniteLimits underlying
      (TopCat.Sheaf.forget AddCommGrpCat.{0} space ⋙ TopCat.Presheaf.stalkFunctor (X:=space) AddCommGrpCat.{0} (planeMap k p))
  let : PreservesFiniteLimits (atLift k p ⋙ forget₂ _ AddCommGrpCat.{0}) :=
    preservesFiniteLimits_of_natIso (forgetIso k p).symm
  exact preservesFiniteLimits_of_reflects_of_preserves _ (forget₂ _ AddCommGrpCat.{0})

theorem colimit : PreservesFiniteColimits (atLift k p) := by
  let : PreservesFiniteColimits (additive (planeMap k p)) :=
    let := topColimits (X:=space) (planeMap k p)
    comp_preservesFiniteColimits underlying
      (TopCat.Sheaf.forget AddCommGrpCat.{0} space ⋙ TopCat.Presheaf.stalkFunctor (X:=space) AddCommGrpCat.{0} (planeMap k p))
  let : PreservesFiniteColimits (atLift k p ⋙ forget₂ _ AddCommGrpCat.{0}) :=
    preservesFiniteColimits_of_natIso (forgetIso k p).symm
  exact preservesFiniteColimits_of_reflects_of_preserves _ (forget₂ _ AddCommGrpCat.{0})

end
end KSValuation