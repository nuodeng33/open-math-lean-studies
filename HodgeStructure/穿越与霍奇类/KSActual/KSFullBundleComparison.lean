import KSFullBundleSheaf

namespace KSBundle
open Filter Topology KSProjection KSRegular KSNative KSInvariant
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSRegular (Model)
open TopologicalSpace (Opens)
open KSTranslate (Transport)
open KSLevel (Weight)
open KSPlane (Δ shift)
open KSPin (defined)
open KSRestrict (reads smaller)
open scoped KSRestrict
open KSDown (Stage)
variable {M W : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
    {S : Model M} {A : Weight M} {X : V → M →+ M} {F : Transport M}
    {k : Fin 6} {Ω Ψ Θ : Domain} {u : Stage S A X F} {q : V → M →ₗ[ℂ] W}
    {i : ℤ}
variable {H : Set V} {G : Transport W}
open KSSite (space functionsOn Sheaves)
open CategoryTheory Opposite

open KSRestrict (values onSupport)
variable (k : Fin 6) (u : Stage S A X F) (b : Bundle G) (h : ModelAt S A i F q H G)

include h in
def onOpen (Ω : Domain) :
    values k u q i Ω ≃ₗ[functions Ω] sections k H b Ω where
  toFun x := ⟨x.val,(description u h).mp x.property⟩
  invFun x := ⟨x.val,(description u h).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include h in
def comparison : onSupport k u q i ≅ geometric k H b where
  hom.val :=
    { app := fun O => by
        let w := ModuleCat.ofHom (R:=↥(functions (unop O)))
          (X:=↥(values k u q i (unop O))) (Y:=↥(sections k H b (unop O)))
          (onOpen k u b h (unop O)).toLinearMap
        exact w
      naturality := by
        intro O L e
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        rfl }
  inv.val :=
    { app := fun O => by
        let w := ModuleCat.ofHom (R:=↥(functions (unop O)))
          (X:=↥(sections k H b (unop O))) (Y:=↥(values k u q i (unop O)))
          (onOpen k u b h (unop O)).symm.toLinearMap
        exact w
      naturality := by
        intro O L e
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        rfl }
  hom_inv_id := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro O
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  inv_hom_id := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro O
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

end
end KSBundle