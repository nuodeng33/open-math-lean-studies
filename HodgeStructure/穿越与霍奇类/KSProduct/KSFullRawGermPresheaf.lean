import KSFullSlitExact

namespace KSRawGerm
open CategoryTheory Opposite KSOctet KSFlex
open scoped Matrix Manifold ContDiff
noncomputable section

open TopCat.Presheaf (stalk germ)
open CategoryTheory.Limits
variable {R : Type} [CommRing R] {z : space}
    (φ : R →+* Local z) {Ω Ψ : Opened} (M : PresheafOfModules.{0} functionsOn)

abbrev points (x : space) (M : PresheafOfModules.{0} functionsOn) := ↥(stalk M.presheaf x)

def fibre : ModuleCat.{0} R :=
  letI : Module (Local z) (points z M) := KSValuation.stalkModule M z
  letI : Module R (points z M) := Module.compHom _ φ
  ModuleCat.of R (points z M)

def image (h : z ∈ Ω) (x : M.obj (op Ω)) : fibre φ M :=
  germ M.presheaf Ω z h x

theorem germAdd (h : z ∈ Ω) (x y : M.obj (op Ω)) :
    image φ M h (x+y)=image φ M h x + image φ M h y :=
  map_add (germ M.presheaf Ω z h).hom x y

theorem germSmul (h : z ∈ Ω)
    (r : functionsOn.obj (op Ω)) (x : M.obj (op Ω))
    (s : R) (e : φ s=toLocal h r) :
    image φ M h (r • x)=s • image φ M h x := by
  let : Module (Local z) (points z M) := KSValuation.stalkModule M z
  change _ = φ s • (germ M.presheaf Ω z h x)
  rw [e]
  exact PresheafOfModules.germ_ringCat_smul M z Ω h r x

theorem imageRep (x : fibre φ M) :
    ∃ Ω : Opened, ∃ h : z ∈ Ω, ∃ f : M.obj (op Ω), image φ M h f=x :=
  TopCat.Presheaf.exists_germ_eq M.presheaf x

theorem germRes (e : Ω ≤ Ψ) (h : z ∈ Ω) (x : M.obj (op Ψ)) :
    image φ M h (M.map (homOfLE e).op x)=image φ M (e h) x :=
  TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE e) _ h x

theorem simultaneous (r : R) (x : fibre φ M) :
    ∃ Ω : Opened, ∃ h : z ∈ Ω, ∃ a : functionsOn.obj (op Ω), ∃ u : M.obj (op Ω),
      toLocal h a=φ r ∧ image φ M h u=x := by
  obtain ⟨Ψ,t,w,v⟩ := TopCat.Presheaf.exists_germ_eq analytic.obj (φ r)
  obtain ⟨Ω,e,h,u,m⟩ := TopCat.Presheaf.exists_le_germ_eq M.presheaf x t
  exact ⟨Ω,h,cut e w,u,(smaller e h w).trans v,m⟩

end
end KSRawGerm