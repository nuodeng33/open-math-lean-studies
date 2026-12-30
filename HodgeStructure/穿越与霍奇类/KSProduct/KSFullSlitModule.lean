import KSFullFlexFixed
import Mathlib.Topology.Sheaves.Sheafify

namespace KSSlit
open CategoryTheory Opposite KSOctet KSFlex
open scoped Matrix Manifold ContDiff
noncomputable section

open TopCat.Presheaf (stalk germ)
open CategoryTheory.Limits
variable {R : Type} [CommRing R] {z : space}
    (φ : R →+* Local z) {Ω Ψ : Opened}

abbrev additive (x : space) : Sheaves ⥤ AddCommGrpCat.{0} :=
  SheafOfModules.toSheaf.{0} analytic ⋙
    TopCat.Sheaf.forget AddCommGrpCat.{0} space ⋙ TopCat.Presheaf.stalkFunctor _ x

abbrev points (x : space) (M : Sheaves) := ↥(stalk M.val.presheaf x)

def fibre (M : Sheaves) : ModuleCat.{0} R :=
  letI : Module (Local z) (points z M) := KSValuation.stalkModule M.val z
  letI : Module R (points z M) := Module.compHom _ φ
  ModuleCat.of R (points z M)

def image (M : Sheaves) (h : z ∈ Ω) (x : M.val.obj (op Ω)) : fibre φ M :=
  germ M.val.presheaf Ω z h x

theorem germSmul (M : Sheaves) (h : z ∈ Ω)
    (r : analytic.obj.obj (op Ω)) (x : M.val.obj (op Ω))
    (s : R) (e : φ s=toLocal h r) :
    image φ M h (r • x)=s • image φ M h x := by
  let : Module (Local z) (points z M) := KSValuation.stalkModule M.val z
  change _ = φ s • (germ M.val.presheaf Ω z h x)
  rw [e]
  exact PresheafOfModules.germ_ringCat_smul M.val z Ω h r x

theorem imageRep (M : Sheaves) (x : fibre φ M) :
    ∃ Ω : Opened, ∃ h : z ∈ Ω, ∃ f : M.val.obj (op Ω), image φ M h f=x :=
  TopCat.Presheaf.exists_germ_eq M.val.presheaf x

theorem simultaneous (M : Sheaves) (r : R) (x : fibre φ M) :
    ∃ Ω : Opened, ∃ h : z ∈ Ω, ∃ a : analytic.obj.obj (op Ω), ∃ u : M.val.obj (op Ω),
      toLocal h a=φ r ∧ image φ M h u=x := by
  obtain ⟨Ψ,t,w,v⟩ := TopCat.Presheaf.exists_germ_eq analytic.obj (φ r)
  obtain ⟨Ω,e,h,u,m⟩ := TopCat.Presheaf.exists_le_germ_eq M.val.presheaf x t
  exact ⟨Ω,h,cut e w,u,(smaller e h w).trans v,m⟩

end
end KSSlit