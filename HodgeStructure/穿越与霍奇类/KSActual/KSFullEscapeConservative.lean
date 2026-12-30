import KSFullEscapeHomotopy

namespace KSEscape
open CategoryTheory CategoryTheory.Limits KSSite KSValuation KSConductor KSDeflate KSDown
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open HomologicalComplex
variable (k : Fin 6)

theorem conservative {M N : Sheaves} (f : M ⟶ N)
    (h : ∀ p : V, IsIso ((atLift k p).map f)) : IsIso f := by
  suffices IsIso ((SheafOfModules.toSheaf.{0} KSSite.analytic).map f) by
    exact isIso_of_reflects_iso f (SheafOfModules.toSheaf.{0} KSSite.analytic)
  apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso _).mpr
  intro x
  obtain ⟨p,rfl⟩ := KSProjection.onto k x
  let := h p
  change IsIso ((additive (KSDeck.planeMap k p)).map f)
  rw [←NatIso.isIso_map_iff (forgetIso k p)]
  change IsIso ((forget₂ (KSJet.Cat p) AddCommGrpCat.{0}).map ((atLift k p).map f))
  infer_instance

theorem exactTest {M N : ShortComplex Sheaves} (f : M ⟶ N)
    (h : ∀ p : V, ShortComplex.QuasiIso ((atLift k p).mapShortComplex.map f)) :
    ShortComplex.QuasiIso f := by
  rw [ShortComplex.quasiIso_iff]
  apply conservative k
  intro p
  let := KSValuation.limit k p
  let := KSValuation.colimit k p
  have m := (ShortComplex.quasiIso_iff _).mp (h p)
  have w : IsIso ((M.mapHomologyIso (atLift k p)).hom ≫
      (atLift k p).map (ShortComplex.homologyMap f)) := by
    rw [←ShortComplex.mapHomologyIso_hom_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_left (M.mapHomologyIso (atLift k p)).hom _

theorem quasiTest {M N : CochainComplex Sheaves ℤ} (f : M ⟶ N)
    (h : ∀ p : V, QuasiIso ((mapped k p).map f)) : QuasiIso f := by
  apply (quasiIso_iff f).mpr
  intro i
  rw [quasiIsoAt_iff]
  apply exactTest k
  intro p
  exact (quasiIsoAt_iff _ i).mp ((quasiIso_iff _).mp (h p) i)

end
end KSEscape