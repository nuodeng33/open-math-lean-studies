import KSFullValuationRing

namespace KSValuation
open CategoryTheory Opposite KSProjection KSInvariant KSSite
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSStem (coefficient)
open KSPin (R)
open TopCat.Presheaf (stalk germ)
variable (k : Fin 6) (p : V) {Ω Ψ : Domain}

abbrev additive (y : space) : Sheaves ⥤ AddCommGrpCat.{0} :=
  SheafOfModules.toSheaf.{0} KSSite.analytic ⋙
    TopCat.Sheaf.forget AddCommGrpCat.{0} space ⋙ TopCat.Presheaf.stalkFunctor _ y

abbrev points (y : space) (M : Sheaves) := ↥(stalk M.val.presheaf y)

abbrev stalkModule {Z : TopCat.{0}} {T : Z.Presheaf RingCat.{0}} (A : PresheafOfModules.{0} T)
    (x : Z) : Module ↥(stalk T x) ↥(stalk A.presheaf x) := inferInstance

def fibre (M : Sheaves) : KSJet.Cat p :=
  letI : Module (Scalar (planeMap k p)) (points (planeMap k p) M) :=
    stalkModule M.val (planeMap k p)
  letI : Module (R p) (points (planeMap k p) M) :=
    Module.compHom _ (scalar k p)
  ModuleCat.of (R p) (points (planeMap k p) M)

def image (M : Sheaves) (h : planeMap k p ∈ Ω) (x : M.val.obj (op Ω)) : fibre k p M :=
  germ M.val.presheaf Ω (planeMap k p) h x

theorem germSmul (M : Sheaves) (h : planeMap k p ∈ Ω)
    (r : KSSite.analytic.obj.obj (op Ω)) (x : M.val.obj (op Ω)) :
    image k p M h (r • x)=coefficient k h r • image k p M h x := by
  let : Module (Scalar (planeMap k p)) (points (planeMap k p) M) :=
    stalkModule M.val (planeMap k p)
  change _ = scalar k p (coefficient k h r) • (germ M.val.presheaf Ω (planeMap k p) h x)
  erw [germRingEq k p h r]
  exact PresheafOfModules.germ_ringCat_smul M.val (planeMap k p) Ω h r x

theorem imageRep (M : Sheaves) (x : fibre k p M) :
    ∃ Ω : Domain, ∃ h : planeMap k p ∈ Ω, ∃ f : M.val.obj (op Ω), image k p M h f=x :=
  TopCat.Presheaf.exists_germ_eq M.val.presheaf x

theorem simultaneous (M : Sheaves) (r : R p) (x : fibre k p M) :
    ∃ Ω : Domain, ∃ h : planeMap k p ∈ Ω, ∃ a : functions Ω, ∃ u : M.val.obj (op Ω),
      coefficient k h a=r ∧ image k p M h u=x := by
  obtain ⟨Ψ,t,w,rfl⟩ := KSStem.scalarExists k r
  obtain ⟨Ω,e,h,u,m⟩ := TopCat.Presheaf.exists_le_germ_eq M.val.presheaf x t
  exact ⟨Ω,h,cut e w,u,KSStem.scalarRestrict k e h w,m⟩

end
end KSValuation