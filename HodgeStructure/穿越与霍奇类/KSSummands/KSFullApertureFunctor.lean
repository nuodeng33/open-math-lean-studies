import KSFullApertureTerms

namespace KSAperture
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOctet (space Sheaves)
open scoped KSRealStalk KSOctet KSSlit
variable (U : Domain) (M : Sheaves) {N : Sheaves} {Ω Ψ : Domain} {p : space}

variable (f : M ⟶ N)

def onOpen (O : (TopologicalSpace.Opens space)ᵒᵖ) :
    terms U M O →ₗ[KSOctet.analytic.obj.obj O] terms U N O where
  toFun x := ⟨f.val.app O x.val,by
    intro p h v
    exact (KSSlit.atGerm (scalar p) f h x.val).symm.trans
      ((congrArg (fun y => act p f y) (x.property p h v)).trans (map_zero (act p f).hom))⟩
  map_add' x y := Subtype.ext (map_add (f.val.app O).hom x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (f.val.app O).hom r x.val)

def send : extend U M ⟶ extend U N where
  val :=
    { app := fun O => by
        let w := ModuleCat.ofHom (R:=↥(KSOctet.analytic.obj.obj O))
          (X:=↥(terms U M O)) (Y:=↥(terms U N O)) (onOpen U M f O)
        exact w
      naturality := by
        intro O P e
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        let t : terms U M O := x
        exact PresheafOfModules.naturality_apply f.val e t.val }

theorem intertwine :
    send U M f ≫ incl U N=incl U M ≫ f := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro O
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

def operation : Sheaves ⥤ Sheaves where
  obj := extend U
  map := fun f => send U _ f
  map_id A := by
    rw [←cancel_mono (incl U A),intertwine,Category.id_comp,Category.comp_id]
  map_comp {A B C} g h := by
    rw [←cancel_mono (incl U C),intertwine,Category.assoc,intertwine,
      ←Category.assoc (send U A g),intertwine,Category.assoc]

instance additive : (operation U).Additive where
  map_add {A B} g h := by
    change send U A (g+h)=send U A g+send U A h
    rw [←cancel_mono (incl U B),intertwine,Preadditive.add_comp,intertwine,
      intertwine,Preadditive.comp_add]

end
end KSAperture