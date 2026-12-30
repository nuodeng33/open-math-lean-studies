import KSFullValuationModule

namespace KSValuation
open CategoryTheory Opposite KSProjection KSInvariant KSSite
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSStem (coefficient)
open KSPin (R)
open TopCat.Presheaf (stalk germ)
variable (k : Fin 6) (p : V) {Ω Ψ : Domain}

variable {M N : Sheaves} (f : M ⟶ N)

theorem mapImage (h : planeMap k p ∈ Ω) (x : M.val.obj (op Ω)) :
    (additive (planeMap k p)).map f (image k p M h x) =
      image k p N h (f.val.app (op Ω) x) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply Ω (planeMap k p) h
    ((PresheafOfModules.toPresheaf _).map f.val) x

def act : fibre k p M ⟶ fibre k p N :=
  ModuleCat.ofHom (R:=R p) (X:=↥(fibre k p M)) (Y:=↥(fibre k p N))
    { toFun := fun x => (additive (planeMap k p)).map f x
      map_add' := fun x y => map_add ((additive (planeMap k p)).map f).hom x y
      map_smul' := by
        intro r x
        obtain ⟨Ω,h,a,u,rfl,rfl⟩ := simultaneous k p M r x
        rw [RingHom.id_apply]
        erw [←germSmul k p M h a u,mapImage,mapImage]
        change image k p N h ((f.val.app (op Ω)).hom ((show KSSite.analytic.obj.obj (op Ω) from a) • u)) = _
        rw [map_smul]
        exact germSmul k p N h a _ }

theorem atGerm (h : planeMap k p ∈ Ω) (x : M.val.obj (op Ω)) :
    act k p f (image k p M h x)=image k p N h (f.val.app (op Ω) x) :=
  mapImage k p f h x

end
end KSValuation