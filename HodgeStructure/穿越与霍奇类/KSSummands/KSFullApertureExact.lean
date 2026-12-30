import KSFullGeometricLocusTable

namespace KSAperture
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOctet (space Sheaves)
open scoped KSRealStalk KSOctet KSSlit

open HomologicalComplex
abbrev Domain := KSOctet.Opened
abbrev scalar (p : space) := RingHom.id (KSFlex.Local p)
abbrev atLift (p : space) := KSSlit.atLift (scalar p)
abbrev mapped (p : space) := KSGeometricLocus.atStalk (scalar p)
abbrev fibre (p : space) := KSSlit.fibre (scalar p)
abbrev image (p : space) {Ω : Domain} := KSSlit.image (Ω:=Ω) (scalar p)
abbrev act (p : space) {M N : Sheaves} (f : M ⟶ N) := KSSlit.act (scalar p) f

theorem conservative {M N : Sheaves} (f : M ⟶ N)
    (h : ∀ p : space, IsIso ((atLift p).map f)) : IsIso f := by
  suffices IsIso ((SheafOfModules.toSheaf.{0} KSOctet.analytic).map f) by
    exact isIso_of_reflects_iso f (SheafOfModules.toSheaf.{0} KSOctet.analytic)
  apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso _).mpr
  intro p
  let := h p
  change IsIso ((KSSlit.additive p).map f)
  rw [←NatIso.isIso_map_iff (KSSlit.forgetIso (scalar p))]
  change IsIso ((forget₂ (ModuleCat.{0} (KSFlex.Local p)) AddCommGrpCat.{0}).map ((atLift p).map f))
  infer_instance

theorem exactTest {M N : ShortComplex Sheaves} (f : M ⟶ N)
    (h : ∀ p : space, ShortComplex.QuasiIso ((atLift p).mapShortComplex.map f)) :
    ShortComplex.QuasiIso f := by
  rw [ShortComplex.quasiIso_iff]
  apply conservative
  intro p
  have m := (ShortComplex.quasiIso_iff _).mp (h p)
  have w : IsIso ((M.mapHomologyIso (atLift p)).hom ≫
      (atLift p).map (ShortComplex.homologyMap f)) := by
    rw [←ShortComplex.mapHomologyIso_hom_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_left (M.mapHomologyIso (atLift p)).hom _

theorem quasiTest {M N : CochainComplex Sheaves ℤ} (f : M ⟶ N)
    (h : ∀ p : space, QuasiIso ((mapped p).map f)) : QuasiIso f := by
  apply (quasiIso_iff f).mpr
  intro i
  rw [quasiIsoAt_iff]
  apply exactTest
  intro p
  exact (quasiIsoAt_iff _ i).mp ((quasiIso_iff _).mp (h p) i)

end
end KSAperture