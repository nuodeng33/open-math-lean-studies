import KSFullSlitModule

namespace KSSlit
open CategoryTheory Opposite KSOctet KSFlex
open scoped Matrix Manifold ContDiff
noncomputable section

open TopCat.Presheaf (stalk germ)
open CategoryTheory.Limits
variable {R : Type} [CommRing R] {z : space}
    (φ : R →+* Local z) {Ω Ψ : Opened}

variable {M N : Sheaves} (f : M ⟶ N)

theorem mapImage (h : z ∈ Ω) (x : M.val.obj (op Ω)) :
    (additive z).map f (image φ M h x) =
      image φ N h (f.val.app (op Ω) x) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply Ω z h
    ((PresheafOfModules.toPresheaf _).map f.val) x

def act : fibre φ M ⟶ fibre φ N :=
  ModuleCat.ofHom (R:=R) (X:=↥(fibre φ M)) (Y:=↥(fibre φ N))
    { toFun := fun x => (additive z).map f x
      map_add' := fun x y => map_add ((additive z).map f).hom x y
      map_smul' := by
        intro r x
        obtain ⟨Ω,h,a,u,d,rfl⟩ := simultaneous φ M r x
        rw [RingHom.id_apply]
        erw [←germSmul φ M h a u r d.symm,mapImage,mapImage]
        change image φ N h ((f.val.app (op Ω)).hom (a • u)) = _
        rw [map_smul]
        exact germSmul φ N h a _ r d.symm }

theorem atGerm (h : z ∈ Ω) (x : M.val.obj (op Ω)) :
    act φ f (image φ M h x)=image φ N h (f.val.app (op Ω) x) :=
  mapImage φ f h x

end
end KSSlit