import KSFullRawGermFunctor

namespace KSRawGerm
open CategoryTheory Opposite KSOctet KSFlex
open scoped Matrix Manifold ContDiff
noncomputable section

open TopCat.Presheaf (stalk germ)
open CategoryTheory.Limits
variable {R : Type} [CommRing R] {z : space}
    (φ : R →+* Local z) {Ω Ψ : Opened} (M : PresheafOfModules.{0} functionsOn)

abbrev adj := PresheafOfModules.sheafificationAdjunction.{0} (R:=analytic) (𝟙 analytic.obj)

def comparison : fibre φ M ⟶ KSSlit.fibre φ (KSProductOpen.sheafify.obj M) :=
  act φ (adj.unit.app M)

theorem natural {P : PresheafOfModules.{0} functionsOn} (f : M ⟶ P) :
    act φ f ≫ comparison φ P =
      comparison φ M ≫ KSSlit.act φ (KSProductOpen.sheafify.map f) := by
  have h := congrArg (atLift φ).map (adj.unit.naturality f)
  refine ((atLift φ).map_comp f (adj.unit.app P)).symm.trans (h.trans ?_)
  exact (atLift φ).map_comp (adj.unit.app M) _

theorem invertible : IsIso (comparison φ M) := by
  suffices IsIso ((forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}).map (comparison φ M)) by
    exact isIso_of_reflects_iso _ (forget₂ _ AddCommGrpCat.{0})
  change IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z).map
    ((PresheafOfModules.toPresheaf _).map (adj.unit.app M)))
  exact TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso z AddCommGrpCat.{0} M.presheaf

def iso : fibre φ M ≅ KSSlit.fibre φ (KSProductOpen.sheafify.obj M) :=
  @asIso _ _ _ _ (comparison φ M) (invertible φ M)

end
end KSRawGerm