import KSFullExtZeroTerms

namespace KSExtZero
open CategoryTheory CategoryTheory.Limits Opposite KSSite KSProjection
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSValuation (atLift fibre imageRep atGerm)
open scoped KSProbe
variable (k : Fin 6) (U : Domain) (M : Sheaves) {N : Sheaves} {Ω Ψ : Domain} {p : V}

variable (f : M ⟶ N)

def onOpen (O : (TopologicalSpace.Opens space)ᵒᵖ) :
    terms k U M O →ₗ[KSSite.analytic.obj.obj O] terms k U N O where
  toFun x := ⟨f.val.app O x.val,by
    intro p h v
    rw [←KSValuation.atGerm k p f h x.val,x.property p h v]
    exact map_zero (KSValuation.act k p f).hom⟩
  map_add' x y := Subtype.ext (map_add (f.val.app O).hom x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (f.val.app O).hom r x.val)

def send : extend k U M ⟶ extend k U N where
  val :=
    { app := fun O => by
        let w := ModuleCat.ofHom (R:=↥(KSSite.analytic.obj.obj O))
          (X:=↥(terms k U M O)) (Y:=↥(terms k U N O)) (onOpen k U M f O)
        exact w
      naturality := by
        intro O P e
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        let t : terms k U M O := x
        exact PresheafOfModules.naturality_apply f.val e t.val }

theorem intertwine :
    send k U M f ≫ incl k U N=incl k U M ≫ f := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro O
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

def operation : Sheaves ⥤ Sheaves where
  obj := extend k U
  map := fun f => send k U _ f
  map_id A := by
    rw [←cancel_mono (incl k U A),intertwine,Category.id_comp,Category.comp_id]
  map_comp {A B C} g h := by
    rw [←cancel_mono (incl k U C),intertwine,Category.assoc,intertwine,
      ←Category.assoc (send k U A g),intertwine,Category.assoc]

instance additive : (operation k U).Additive where
  map_add {A B} g h := by
    change send k U A (g+h)=send k U A g+send k U A h
    rw [←cancel_mono (incl k U B),intertwine,Preadditive.add_comp,intertwine,
      intertwine,Preadditive.comp_add]

end
end KSExtZero