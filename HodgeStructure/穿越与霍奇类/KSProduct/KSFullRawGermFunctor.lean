import KSFullRawGermPresheaf

namespace KSRawGerm
open CategoryTheory Opposite KSOctet KSFlex
open scoped Matrix Manifold ContDiff
noncomputable section

open TopCat.Presheaf (stalk germ)
open CategoryTheory.Limits
variable {R : Type} [CommRing R] {z : space}
    (φ : R →+* Local z) {Ω Ψ : Opened} (M : PresheafOfModules.{0} functionsOn)

variable {M} {N : PresheafOfModules.{0} functionsOn} (f : M ⟶ N)

abbrev stalked (x : space) :=
  PresheafOfModules.toPresheaf.{0} functionsOn ⋙ TopCat.Presheaf.stalkFunctor _ x

theorem mapImage (h : z ∈ Ω) (x : M.obj (op Ω)) :
    (stalked z).map f (image φ M h x) = image φ N h (f.app (op Ω) x) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply Ω z h
    ((PresheafOfModules.toPresheaf _).map f) x

def act : fibre φ M ⟶ fibre φ N :=
  ModuleCat.ofHom (R:=R) (X:=↥(fibre φ M)) (Y:=↥(fibre φ N))
    { toFun := fun x => (stalked z).map f x
      map_add' := fun x y => map_add ((stalked z).map f).hom x y
      map_smul' := by
        intro r x
        obtain ⟨Ω,h,a,u,d,rfl⟩ := simultaneous φ M r x
        rw [RingHom.id_apply]
        erw [←germSmul φ M h a u r d.symm,mapImage,mapImage]
        change image φ N h ((f.app (op Ω)).hom (a • u)) = _
        rw [map_smul]
        exact germSmul φ N h a _ r d.symm }

theorem atGerm (h : z ∈ Ω) (x : M.obj (op Ω)) :
    act φ f (image φ M h x)=image φ N h (f.app (op Ω) x) :=
  mapImage φ f h x

def atLift : PresheafOfModules.{0} functionsOn ⥤ ModuleCat.{0} R where
  obj := fibre φ
  map := act φ
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨O,h,t,rfl⟩ := imageRep φ M x
    exact atGerm φ (𝟙 M) h t
  map_comp {M N P} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨O,h,t,rfl⟩ := imageRep φ M x
    change act φ (f ≫ g) (image φ M h t)=act φ g (act φ f (image φ M h t))
    rw [atGerm,atGerm,atGerm]
    rfl

end
end KSRawGerm