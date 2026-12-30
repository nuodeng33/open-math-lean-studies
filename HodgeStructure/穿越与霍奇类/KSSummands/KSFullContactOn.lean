import KSFullContactOff

namespace KSContact
open CategoryTheory CategoryTheory.Limits KSAperture KSPartition KSPieceMaps
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOctet (space Sheaves)
open KSRectangular (Total Ambient)
open KSFlex (Local)
open DerivedCategory
open scoped KSOctet KSProbe KSSlit KSRealStalk
variable {I J : Type} [Fintype I] [Fintype J] {X Y : Total} {a : Sections I} {b : Sections J}
    (h : supported a X) (k : supported b Y)
    {z : space} {R : Type} [CommRing R] (φ : R →+* Local z)
    {n : ℤ} (f : ShiftedHom (Q.obj X) (Q.obj Y) n)

open HomologicalComplex

theorem visible {U : Domain} (e : z ∈ U) (M : Sheaves) :
    IsIso ((KSSlit.atLift φ).map (incl U M)) := by
  suffices IsIso ((forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}).map
      ((KSSlit.atLift φ).map (incl U M))) by
    exact isIso_of_reflects_iso _ (forget₂ _ AddCommGrpCat.{0})
  change IsIso ((KSSlit.atLift φ ⋙ forget₂ _ AddCommGrpCat.{0}).map (incl U M))
  rw [NatIso.isIso_map_iff (KSSlit.forgetIso φ),←NatIso.isIso_map_iff (KSSlit.forgetIso (scalar z))]
  change IsIso ((forget₂ _ AddCommGrpCat.{0}).map ((atLift z).map (incl U M)))
  let := inside U M e
  infer_instance

theorem resolves (i : I) (u : z ∈ a.S i) :
    IsIso ((KSGeometricLocus.atStalk φ).map (addIn a X i)) := by
  let : ∀ m, IsIso (((KSGeometricLocus.atStalk φ).map (addIn a X i)).f m) :=
    fun m => visible φ (contains a i u) (X.X m)
  exact Hom.isIso_of_components _

theorem enters [HasDerivedCategory.{1} (ModuleCat.{0} R)] (i : I) (u : z ∈ a.S i) :
    IsIso ((KSSlit.atLift φ).mapDerivedCategory.map (put a X i)) := by
  let := resolves (X:=X) φ i u
  change IsIso ((Q ⋙ (KSSlit.atLift φ).mapDerivedCategory).map (addIn a X i))
  rw [NatIso.isIso_map_iff (KSSlit.atLift φ).mapDerivedCategoryFactors,Functor.comp_map]
  infer_instance

theorem exits [HasDerivedCategory.{1} (ModuleCat.{0} R)] (i : I) (u : z ∈ a.S i) :
    IsIso ((KSSlit.atLift φ).mapDerivedCategory.map (get a X h i)) := by
  let F := (KSSlit.atLift φ).mapDerivedCategory
  let := enters (X:=X) φ i u
  have e : IsIso (F.map (put a X i) ≫ F.map (get a X h i)) := by
    rw [←Functor.map_comp,matched,CategoryTheory.Functor.map_id]
    infer_instance
  exact IsIso.of_isIso_comp_left (F.map (put a X i)) _

end
end KSContact